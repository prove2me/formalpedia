-- Prove2me | Theorems.hex_58.hex_5b.Thm_FermiTrotter_theorem_1
-- name    : FermiTrotter.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:29.407481+00:00
-- url     : https://prove2.me/theorems/585be155-e112-5294-8e4a-504212bde661
-- title:
--   Theorem 1 — fermionic seminorm of Trotter error: bounds (2) and (3)
-- statement:
--   For every $p\ge1$ and every two-term product formula $S_p$ there is a constant $C$, depending only on $p$ and the formula, with the following property. Let $H=T+V=\sum_{j,k}\tau_{j,k}A_j^\dagger A_k+\sum_{l,m}\nu_{l,m}N_lN_m$ be an interacting-electronic Hamiltonian (1) on $n$ spin orbitals ($\tau$ Hermitian, $V$ Hermitian) for which $S_p$ is a $p$th-order formula. Then for every $0\le\eta\le n$ and $t\ge0$,
--   $$\|S_p(t)-e^{-itH}\|_\eta\le C(\|\tau\|+\|\nu\|_{\max}\eta)^{p-1}\|\tau\|\|\nu\|_{\max}\eta^2t^{p+1}\quad(2),$$
--   and if the interactions are $d$-sparse,
--   $$\|S_p(t)-e^{-itH}\|_\eta\le C(\|\tau\|_{\max}+\|\nu\|_{\max})^{p-1}\|\tau\|_{\max}\|\nu\|_{\max}d^{p+1}\eta t^{p+1}\quad(3).$$
--   Here $\|\cdot\|$ is the spectral norm, $\|\cdot\|_{\max}$ the max-norm, and $\|X\|_\eta=\max_{|\psi_\eta\rangle,|\varphi_\eta\rangle}|\langle\varphi_\eta|X|\psi_\eta\rangle|$ the fermionic η-seminorm (4).
--
--   Differences from the source:
--   - reading: O(·) in (2) and (3) → one ∃ C, depending only on p and the formula, quantified before n, η, d, τ, ν and t, valid for both bounds; reason: the paper's convention: constants depend only on p (footnote 10, Proposition 1)
--   - reading: "interacting-electronic Hamiltonian" (1), Hermiticity never stated → τ Hermitian and V = Σ ν_{lm}N_lN_m Hermitian (not ν Hermitian); reason: a Hamiltonian is Hermitian; T Hermitian ⇔ τ Hermitian, while V Hermitian is weaker than ν Hermitian, so the weaker condition is assumed
--   - reading: "pth-order formula S_p(t)" → HasOrder p F T V: ‖S(t) − e^{−itH}‖ = O(t^{p+1}) as t → 0 (spectral norm) for the given H = T + V; reason: the local order used by the cited commutator-scaling theory [27]; a formula of order p for every H (S_1, Suzuki) satisfies it
--   - encoding: S_p(t) any two-term product formula (e.g. (17)–(18)) → S(t) = ∏_{υ=1}^{Υ} e^{−it a_υ T}e^{−it b_υ V} (υ = 1 leftmost) with real a_υ, b_υ; reason: every product of exponentials of T and V has this form after inserting zero coefficients
--   - reading: t (a simulation time) → t ≥ 0; reason: the bound has t^{p+1}; Proposition 1 integrates over [0, t]
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Theorem 1 (p. 5)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_93.hex_99.Def_FermiTrotter_Formula

open scoped Matrix ComplexOrder

namespace FermiTrotter

/-- **Theorem 1** (fermionic seminorm of Trotter error, p. 5). For every `p ≥ 1` and every
two-term product formula `S_p` there is a constant `C` (depending only on `p` and the formula)
such that, for every interacting-electronic Hamiltonian
`H = T + V = Σ_{j,k} τ_{j,k}A†_jA_k + Σ_{l,m} ν_{l,m}N_lN_m` (1) on `n` spin orbitals (`τ`
Hermitian, `V` Hermitian) for which `S_p` is a `p`th-order formula, every `0 ≤ η ≤ n` and every
`t ≥ 0`,
`‖S_p(t) − e^{−itH}‖_η ≤ C (‖τ‖ + ‖ν‖_max η)^{p−1} ‖τ‖ ‖ν‖_max η² t^{p+1}` (Eq. (2)), and, if the
interactions are `d`-sparse,
`‖S_p(t) − e^{−itH}‖_η ≤ C (‖τ‖_max + ‖ν‖_max)^{p−1} ‖τ‖_max ‖ν‖_max d^{p+1} η t^{p+1}` (Eq. (3)).
Here `‖·‖` is the spectral norm, `‖·‖_max` the max-norm and `‖·‖_η` the fermionic η-seminorm
(4). -/
theorem theorem_1 (p : ℕ) (hp : 1 ≤ p) (F : TwoTermFormula) :
    ∃ C : ℝ, ∀ (n η d : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ) (t : ℝ),
      η ≤ n → τ.IsHermitian → (interaction ν).IsHermitian →
      HasOrder p F (kinetic τ) (interaction ν) → 0 ≤ t →
      seminorm η (F.eval (kinetic τ) (interaction ν) t - evol (kinetic τ + interaction ν) t) ≤
          C * (opNorm τ + maxNorm ν * η) ^ (p - 1) * opNorm τ * maxNorm ν * (η : ℝ) ^ 2 *
            t ^ (p + 1) ∧
      (IsSparse d τ ν →
        seminorm η (F.eval (kinetic τ) (interaction ν) t - evol (kinetic τ + interaction ν) t) ≤
          C * (maxNorm τ + maxNorm ν) ^ (p - 1) * maxNorm τ * maxNorm ν * (d : ℝ) ^ (p + 1) *
            (η : ℝ) * t ^ (p + 1)) := by sorry

end FermiTrotter

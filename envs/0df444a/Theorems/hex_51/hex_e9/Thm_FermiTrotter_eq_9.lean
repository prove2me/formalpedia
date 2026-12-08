-- Prove2me | Theorems.hex_51.hex_e9.Thm_FermiTrotter_eq_9
-- name    : FermiTrotter.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:58.353396+00:00
-- url     : https://prove2.me/theorems/51e9a92c-673a-5c13-8748-7bf79660ef14
-- title:
--   Eq. (9) — alternative bound $\|S_p(t)-e^{-itH}\|_\eta=O((n\|\tau\|_{\max}+\|\nu\|_{\max}\eta)^{p-1}\|\tau\|_{\max}\|\nu\|_{\max}n\eta^2t^{p+1})$
-- statement:
--   For every $p\ge1$ and every two-term product formula $S_p$ there is a constant $C$, depending only on $p$ and the formula, with the following property. Let $H=T+V$ be an interacting-electronic Hamiltonian ($\tau$ Hermitian, $V$ Hermitian) on $n$ spin orbitals for which $S_p$ is a $p$th-order formula. Then for every $0\le\eta\le n$ and $t\ge0$,
--   $$\|S_p(t)-e^{-itH}\|_\eta\le C(n\|\tau\|_{\max}+\|\nu\|_{\max}\eta)^{p-1}\|\tau\|_{\max}\|\nu\|_{\max}n\eta^2t^{p+1}.$$
--
--   Differences from the source:
--   - reading: O(·) → ∃ C depending only on p and the formula, quantified before n, η, τ, ν, t; reason: the paper's convention (footnote 10, Proposition 1)
--   - reading: "interacting-electronic Hamiltonian" (1), Hermiticity never stated → τ Hermitian and V = Σ ν_{lm}N_lN_m Hermitian (not ν Hermitian); reason: a Hamiltonian is Hermitian; T Hermitian ⇔ τ Hermitian, while V Hermitian is weaker than ν Hermitian, so the weaker condition is assumed
--   - reading: "pth-order formula S_p(t)" → HasOrder p F T V: ‖S(t) − e^{−itH}‖ = O(t^{p+1}) as t → 0 (spectral norm) for the given H = T + V; reason: the local order used by the cited commutator-scaling theory [27]; a formula of order p for every H (S_1, Suzuki) satisfies it
--   - encoding: S_p(t) any two-term product formula (e.g. (17)–(18)) → S(t) = ∏_{υ=1}^{Υ} e^{−it a_υ T}e^{−it b_υ V} (υ = 1 leftmost) with real a_υ, b_υ; reason: every product of exponentials of T and V has this form after inserting zero coefficients
--   - reading: t (a simulation time) → t ≥ 0; reason: the bound has t^{p+1}; Proposition 1 integrates over [0, t]
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Alternative path-counting bound, Eq. (9) (p. 7)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_93.hex_99.Def_FermiTrotter_Formula

open scoped Matrix ComplexOrder

namespace FermiTrotter

/-- **Eq. (9)** (alternative path-counting bound, p. 7; proved in Appendix B). For every `p ≥ 1`
and every two-term product formula `S_p` there is a constant `C` (depending only on `p` and the
formula) such that, for every interacting-electronic Hamiltonian (1) on `n` spin orbitals (`τ`
Hermitian, `V` Hermitian) for which `S_p` is a `p`th-order formula, every `0 ≤ η ≤ n` and every
`t ≥ 0`,
`‖S_p(t) − e^{−itH}‖_η ≤ C (n‖τ‖_max + ‖ν‖_max η)^{p−1} ‖τ‖_max ‖ν‖_max n η² t^{p+1}`. -/
theorem eq_9 (p : ℕ) (hp : 1 ≤ p) (F : TwoTermFormula) :
    ∃ C : ℝ, ∀ (n η : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ) (t : ℝ),
      η ≤ n → τ.IsHermitian → (interaction ν).IsHermitian →
      HasOrder p F (kinetic τ) (interaction ν) → 0 ≤ t →
      seminorm η (F.eval (kinetic τ) (interaction ν) t - evol (kinetic τ + interaction ν) t) ≤
        C * ((n : ℝ) * maxNorm τ + maxNorm ν * η) ^ (p - 1) * maxNorm τ * maxNorm ν * (n : ℝ) *
          (η : ℝ) ^ 2 * t ^ (p + 1) := by sorry

end FermiTrotter

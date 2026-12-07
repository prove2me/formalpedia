-- Prove2me | Theorems.hex_a2.hex_b7.Thm_AdessoEoF_theorem_S4
-- name    : AdessoEoF.theorem_S4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:20.701952+00:00
-- url     : https://prove2.me/theorems/a2b7f37c-5dbe-5f1a-9a32-41c7e1c0ac04
-- title:
--   Theorem S4 — minimum principle $S(\rho_A)+\langle T\rangle_\psi\ge\sum_j[-\ln(1-q_j^2)-\kappa_jq_j]$
-- statement:
--   For $m$ pairs $(A_j,B_j)$ and $\alpha_j,\beta_j,\kappa_j>0$ with $\alpha_j\beta_j\ge\kappa_j^2$, let $T=\sum_j[\alpha_jN_{A_j}+\beta_jN_{B_j}-\kappa_j(a_jb_j+a_j^\dagger b_j^\dagger)]$ and $q_j=e^{-w_j}$, where $w_j>0$ solves $\kappa_j\cosh w_j-w_j=(\alpha_j+\beta_j)/2$. Every normalized pure state $|\psi\rangle$ of $A:B$ with finite mean energy satisfies
--
--   $$
--   S(\rho_A)+\langle T\rangle_\psi\ge\sum_j\big[-\ln(1-q_j^2)-\kappa_jq_j\big],
--   $$
--
--   with equality for $\bigotimes_j|\Psi_{q_j}\rangle_{A_jB_j}$. Theorem 2 follows from this with $(\alpha_j,\beta_j,\kappa_j)=\lambda_j(t_j^2,1,t_j)$.
--
--   Differences from the source:
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - encoding: $E(\psi)=S(\rho_A)=-\sum_k c_k^2\ln c_k^2$ → von Neumann entropy (nats) of $\mathrm{Tr}_B|\psi\rangle\langle\psi|$ from a spectral decomposition, valued in $[0,\infty]$; reason: the eigenvalues of $\rho_A$ are the squared Schmidt coefficients; same value
--   - encoding: the real inequality and equality → the same in the extended reals; reason: $S(\rho_A)$ is valued in $[0,\infty]$ and $\langle T\rangle_\psi$ may be negative; same instances
--   - generalization: $m$ pairs → every $m\ge0$; reason: for $m=0$ both sides vanish; specializes to the source for $m\ge1$
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Theorem S4, p. 12, Eqs. (S78)-(S80)

import Mathlib
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Definitions.hex_5f.hex_c6.Def_AdessoEoF_MinPrinciple

open scoped ENNReal

namespace AdessoEoF

/-- **Theorem S4 (minimum principle).** arXiv:2608.01909v3, Theorem S4, p. 12, Eqs. (S78)–(S80).
For `m` pairs `(A_j, B_j)` and `α_j, β_j, κ_j > 0` with `α_j β_j ≥ κ_j²`, let
`T = ∑_j [α_j N_{A_j} + β_j N_{B_j} − κ_j(a_j b_j + a_j† b_j†)]` and `q_j = e^{−w_j}`, where `w_j`
is the positive root of `κ_j cosh w − w = (α_j + β_j)/2`. Every normalized pure state `ψ` of `A:B`
with finite mean energy satisfies `S(ρ_A) + ⟨T⟩_ψ ≥ ∑_j [−ln(1 − q_j²) − κ_j q_j]`, with equality
for `⊗_j |Ψ_{q_j}⟩_{A_jB_j}`. -/
theorem theorem_S4 (m : ℕ) (α β κ : Fin m → ℝ) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)
    (hκ : ∀ j, 0 < κ j) (hαβ : ∀ j, κ j ^ 2 ≤ α j * β j) :
    let q : Fin m → ℝ := fun j => Real.exp (-(calibW (α j) (β j) (κ j)))
    (∀ ψ : BiIdx (Fin m) (Fin m) → ℂ, IsUnitVec ψ → energyVec ψ < ⊤ →
      (((∑ j, (-Real.log (1 - q j ^ 2) - κ j * q j) : ℝ)) : EReal) ≤
        (entEntropy ψ : EReal) + (Texp α β κ ψ : EReal)) ∧
    (entEntropy (prodTmsv q) : EReal) + (Texp α β κ (prodTmsv q) : EReal) =
      (((∑ j, (-Real.log (1 - q j ^ 2) - κ j * q j) : ℝ)) : EReal) := by sorry

end AdessoEoF

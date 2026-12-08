-- Prove2me | Theorems.hex_5e.hex_a5.Thm_RegChannelRenyi_lemma_3_5
-- name    : RegChannelRenyi.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:54:07.111488+00:00
-- url     : https://prove2.me/theorems/5ea57961-6d7f-5617-b793-ef4c63f7f49d
-- title:
--   Lemma 3.5: σ_s = f_{s,A}(ρ) is positive with ρ ≪ σ_s, and A attains the variational suprema (29)-(31); V_s(A,ρ,σ_s) = D_{α,M}(ρ‖σ_s)
-- statement:
--   Let $A>0$, $\rho\in S(H)$ and $s\in[0,1)$, $\alpha=\frac1{1-s}$, and $\sigma_s=f_{s,A}(\rho)$ as in (35). Then $\sigma_s\ge0$, $\rho\ll\sigma_s$, $\operatorname{tr}[\sigma_s]=\operatorname{tr}[\rho A^{s-1}]$ and $\operatorname{tr}[\sigma_sA]=\operatorname{tr}[\rho A^s]$. For $s>0$ the test $A$ attains the suprema in (29) and (30) for $(\rho,\sigma_s)$: for every $X>0$, $\frac{\alpha}{\alpha-1}\log\operatorname{tr}[\rho X^{\frac{\alpha-1}\alpha}]-\log\operatorname{tr}[\sigma_sX]$ and $\alpha\operatorname{tr}[\rho X^{\frac{\alpha-1}\alpha}]-(\alpha-1)\operatorname{tr}[\sigma_sX]$ are at most their values at $X=A$. At $s=0$, for every $X>0$, $\operatorname{tr}[\rho\log X]+1-\operatorname{tr}[\sigma_0X]$ is at most its value at $X=A$ (31). In particular $V_s(A,\rho,\sigma_s)=D_{\alpha,M}(\rho\|\sigma_s)$ (36) ($D_{1,M}=D_M$ at $s=0$).
--
--   Differences from the source:
--   - encoding: "the test A attains the suprema in Equations (29) and (30)" / "(31)" → for every X > 0 the objective at X is ≤ the objective at A ((29), (30) for s > 0; (31) for s = 0); reason: attainment of a supremum by A is exactly these inequalities; Lemma 3.4 (quoted from [3]) is not restated
--   - encoding: d/dt (A + tρ)^s |_{t=0} in (35) → derivative of each matrix entry in t ∈ ℝ; reason: in finite dimension the derivative of a matrix-valued function is entrywise
--   - encoding: traces tr[ρX^s], tr[σ_s X] inside logarithms and linear objectives → real parts of the traces; reason: the traces are real (products of positive semidefinite matrices)
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.5, p. 5

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.5 (arXiv:2609.29885v1, p. 5): for `A > 0`, `ρ ∈ S(H)`, `s ∈ [0,1)` and
`σ_s = f_{s,A}(ρ)` (35): `σ_s ≥ 0`, `ρ ≪ σ_s`, `tr σ_s = tr[ρ A^{s−1}]`, `tr[σ_s A] = tr[ρ A^s]`;
the test `A` attains the suprema (29), (30) (for `s > 0`) and (31) (for `s = 0`) for `(ρ, σ_s)`;
and `V_s(A, ρ, σ_s) = D_{α,M}(ρ‖σ_s)` (36), `α = 1/(1−s)`. -/
theorem lemma_3_5 {d : Type} [Fintype d] [DecidableEq d] (A ρ : Matrix d d ℂ)
    (hA : A.PosDef) (hρ : IsDensity ρ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    let σ := fsA s A ρ
    let α : ℝ := 1 / (1 - s)
    σ.PosSemidef ∧ SuppLE ρ σ ∧
    σ.trace = (ρ * mpow A (s - 1)).trace ∧
    (σ * A).trace = (ρ * mpow A s).trace ∧
    -- `A` attains the supremum in (29)
    (0 < s → ∀ X : Matrix d d ℂ, X.PosDef →
      α / (α - 1) * Real.log (ρ * mpow X ((α - 1) / α)).trace.re - Real.log (σ * X).trace.re ≤
        α / (α - 1) * Real.log (ρ * mpow A ((α - 1) / α)).trace.re -
          Real.log (σ * A).trace.re) ∧
    -- `A` attains the supremum in (30)
    (0 < s → ∀ X : Matrix d d ℂ, X.PosDef →
      α * (ρ * mpow X ((α - 1) / α)).trace.re - (α - 1) * (σ * X).trace.re ≤
        α * (ρ * mpow A ((α - 1) / α)).trace.re - (α - 1) * (σ * A).trace.re) ∧
    -- at `s = 0`, `A` attains the supremum in (31)
    (s = 0 → ∀ X : Matrix d d ℂ, X.PosDef →
      (ρ * mlog X).trace.re + 1 - (σ * X).trace.re ≤
        (ρ * mlog A).trace.re + 1 - (σ * A).trace.re) ∧
    -- (36)
    ((Vfun s A ρ σ : ℝ) : EReal) = measured α ρ σ := by sorry

end RegChannelRenyi

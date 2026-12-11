-- Prove2me | Theorems.hex_60.hex_56.Thm_DupuisDecoupling_SideInfo_lemma_I_9
-- name    : DupuisDecoupling.SideInfo.lemma_I_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:59.976764+00:00
-- url     : https://prove2.me/theorems/6056651b-a88a-5251-b1ec-e22464add66f
-- title:
--   Lemma I.9 — Fannes's inequality
-- statement:
--   Let $\rho,\sigma$ be density operators on $A$ with $\|\rho-\sigma\|_1\le1/e$. Then
--   $$|H(A)_\rho-H(A)_\sigma|\le\|\rho-\sigma\|_1\log|A|+\eta(\|\rho-\sigma\|_1),\qquad\eta(x)=-x\log x,$$
--   with logarithms in base 2, $\|\cdot\|_1$ the (unhalved) trace norm and $e$ the base of the natural logarithm.
--
--   Differences from the source:
--   - encoding: η(0) = −0 log 0 = 0 by convention → −(T · logb 2 T) with Real.logb 2 0 = 0; reason: Lean convention; same value at T = 0 and for T > 0
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.9, p. xvii

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-- **Lemma I.9 (Fannes's inequality)**, Dupuis, arXiv:1004.1641v1, p. xvii: for density
operators `ρ`, `σ` on `A` with `‖ρ − σ‖₁ ⩽ 1/e`,
`|H(A)_ρ − H(A)_σ| ⩽ ‖ρ − σ‖₁ log |A| + η(‖ρ − σ‖₁)`, `η(x) = −x log x`; logarithms base 2,
`‖·‖₁` the unhalved trace norm, `e` the base of the natural logarithm. -/
theorem lemma_I_9 {A : Type} [Fintype A] [DecidableEq A] (ρ σ : Matrix A A ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (hclose : WildeQIT.traceNorm (ρ - σ) ≤ 1 / Real.exp 1) :
    |vnEntropy ρ - vnEntropy σ| ≤
      WildeQIT.traceNorm (ρ - σ) * Real.logb 2 (Fintype.card A) +
        -(WildeQIT.traceNorm (ρ - σ) * Real.logb 2 (WildeQIT.traceNorm (ρ - σ))) := by sorry

end DupuisDecoupling.SideInfo

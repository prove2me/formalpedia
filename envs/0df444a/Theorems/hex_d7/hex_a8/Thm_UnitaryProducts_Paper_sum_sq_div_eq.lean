-- Prove2me | Theorems.hex_d7.hex_a8.Thm_UnitaryProducts_Paper_sum_sq_div_eq
-- name    : UnitaryProducts.Paper.sum_sq_div_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:22.63516+00:00
-- url     : https://prove2.me/theorems/d7a8d5ee-7e03-5b9f-9b75-614abf2f4737
-- title:
--   Paper: sum sq div eq
-- statement:
--   The sum of squares $\sum_{j<N}(j/N)^2=N/3-1/2+1/(6N)$: the trapezoid rule on $N$ steps
--   overestimates $\int_0^1s^2\,ds=1/3$ by exactly $1/(6N^2)$.
--
--   The proof is induction for $6\sum_{j<n}j^2=(n-1)n(2n-1)$, then division by $N^2$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L107-L124
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L107-L124

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose

theorem UnitaryProducts.Paper.sum_sq_div_eq {N : ℕ} (hN : 0 < N) :
    ∑ j ∈ Finset.range N, ((j : ℝ) / N) ^ 2 = N / 3 - 1 / 2 + 1 / (6 * N) := by sorry

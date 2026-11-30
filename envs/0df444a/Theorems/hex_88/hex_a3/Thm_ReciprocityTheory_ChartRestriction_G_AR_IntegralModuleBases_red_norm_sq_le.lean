-- Prove2me | Theorems.hex_88.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_AR_IntegralModuleBases_red_norm_sq_le
-- name    : ReciprocityTheory.ChartRestriction.G.AR.IntegralModuleBases.red_norm_sq_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:56:22.839874+00:00
-- url     : https://prove2.me/theorems/88a3ff6d-8c60-42e4-8e7b-648d8e670304
-- title:
--   Integral Module Bases: red norm sq le
-- statement:
--   The Integral Module Bases construction uses the red norm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/IntegralModuleBases/NormGsoSqLeTwoPowMulOfValEqAdd.lean#L103-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/IntegralModuleBases/NormGsoSqLeTwoPowMulOfValEqAdd.lean#L103-L136

import Definitions.hex_27.hex_48.Def_ReciprocityTheory_ReducedBases_LatticeReduction
import Definitions.hex_5a.hex_1b.Def_ReciprocityTheory_ReducedBases_TBInjective
import Definitions.hex_d4.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_IntegralModuleBases_NormGsoSqLeTwoPowMulOfValEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.IntegralModuleBases
open Finset InnerProductSpace ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.IntegralModuleBases.red_norm_sq_le (b : Fin d → E) (hr : IsRed b) (m D : ℝ) (hm0 : 0 < m)
    (hm : ∀ i, m ≤ ‖b i‖ ^ 2) (hD : (Matrix.gram ℝ b).det ≤ D) (i : Fin d) :
    ‖b i‖ ^ 2 ≤ 2 ^ (d * (d - 1)) * D / m ^ (d - 1) := by sorry

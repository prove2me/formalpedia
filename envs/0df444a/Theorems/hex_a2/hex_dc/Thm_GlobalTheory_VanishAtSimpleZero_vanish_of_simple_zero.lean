-- Prove2me | Theorems.hex_a2.hex_dc.Thm_GlobalTheory_VanishAtSimpleZero_vanish_of_simple_zero
-- name    : GlobalTheory.VanishAtSimpleZero.vanish_of_simple_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:19:38.578868+00:00
-- url     : https://prove2.me/theorems/a2dc72fc-d50f-5713-9ed3-cb2ede1e2067
-- title:
--   Vanish At Simple Zero: vanish of simple zero
-- statement:
--   The Vanish At Simple Zero construction uses the vanish of simple zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/VanishOfSimpleZero.lean#L54-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/VanishOfSimpleZero.lean#L54-L98

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_52.hex_03.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Vanish
import Definitions.hex_fd.hex_01.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MvDivIntegrand
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_VanishOfSimpleZero
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.VanishAtSimpleZero
open Filter Metric

theorem GlobalTheory.VanishAtSimpleZero.vanish_of_simple_zero {n : ℕ} (hn : 0 < n) {u w : V n → ℂ} {s : Fin n → V n → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hu : ContinuousAt u 0) (hs : ∀ k, DifferentiableAt ℂ (s k) 0)
    (hw : DifferentiableAt ℂ w 0) (hw0 : w 0 ≠ 0) (hs0 : ∀ k, s k 0 = 0)
    (hdet : (fderiv ℂ (fun z : V n => (WithLp.toLp 2 fun k => s k z / w z : V n)) 0).det ≠ 0)
    (hint : ∫⁻ z in ball (0 : V n) ρ,
      ENNReal.ofReal (‖u z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-(n : ℝ))) < ⊤) : u 0 = 0 := by sorry

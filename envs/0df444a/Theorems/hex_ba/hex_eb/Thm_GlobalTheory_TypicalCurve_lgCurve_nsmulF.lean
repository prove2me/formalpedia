-- Prove2me | Theorems.hex_ba.hex_eb.Thm_GlobalTheory_TypicalCurve_lgCurve_nsmulF
-- name    : GlobalTheory.TypicalCurve.lgCurve_nsmulF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:49:21.143637+00:00
-- url     : https://prove2.me/theorems/baebacda-8a4e-5a04-aa7a-7f57de754967
-- title:
--   Typical Curve: lg Curve nsmul F
-- statement:
--   The Typical Curve construction uses the lg Curve nsmul F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/TypicalCurvesOfTypeOfTypicalTangents.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/TypicalCurvesOfTypeOfTypicalTangents.lean#L55-L61

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalCurvesOfTypeOfTypicalTangents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypicalCurve
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh ReciprocityTheory.ChartRestriction.G.Sh.PTb
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.TypicalCurve.lgCurve_nsmulF (G : LogFGL v d) {ga : Fin d → PowerSeries C} (h : IsCurve v ga) :
    ∀ n a, G.lgCurve (G.nsmulF n ga) a = (n : C) • G.lgCurve ga a
  := by sorry

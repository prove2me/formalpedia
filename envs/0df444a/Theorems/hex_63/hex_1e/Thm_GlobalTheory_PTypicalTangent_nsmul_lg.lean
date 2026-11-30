-- Prove2me | Theorems.hex_63.hex_1e.Thm_GlobalTheory_PTypicalTangent_nsmul_lg
-- name    : GlobalTheory.PTypicalTangent.nsmul_lg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:28.247902+00:00
-- url     : https://prove2.me/theorems/631ed553-f44a-516e-bcf3-305510c499a8
-- title:
--   PTypical Tangent: nsmul lg
-- statement:
--   The PTypical Tangent construction uses the nsmul lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L42-L52

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.PTypicalTangent.nsmul_lg (G : LogFGL v d) {ga : Fin d → PowerSeries C} (h : PTGood v ga) :
    ∀ n a, G.lgCurve (G.nsmulF n ga) a = (n : C) • G.lgCurve ga a
  := by sorry

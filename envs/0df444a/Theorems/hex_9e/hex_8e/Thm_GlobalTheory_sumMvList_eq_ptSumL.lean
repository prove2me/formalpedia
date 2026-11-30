-- Prove2me | Theorems.hex_9e.hex_8e.Thm_GlobalTheory_sumMvList_eq_ptSumL
-- name    : GlobalTheory.sumMvList_eq_ptSumL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:46.84482+00:00
-- url     : https://prove2.me/theorems/9e8edc10-5a70-4d35-9b2c-f6bfd7724e27
-- title:
--   Global Theory: sum Mv List eq pt Sum L
-- statement:
--   The Global Theory construction uses the sum Mv List eq pt Sum L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/TypicalBasisCoordinates.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/TypicalBasisCoordinates.lean#L9-L14

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory

theorem GlobalTheory.sumMvList_eq_ptSumL {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
    (G : LogFGL v d) {τ : Type} (l : List (Fin d → MvPowerSeries τ C)) :
    sumMvList G l = ptSumL G l := by sorry

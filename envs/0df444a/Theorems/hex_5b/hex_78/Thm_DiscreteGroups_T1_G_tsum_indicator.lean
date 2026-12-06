-- Prove2me | Theorems.hex_5b.hex_78.Thm_DiscreteGroups_T1_G_tsum_indicator
-- name    : DiscreteGroups.T1.G.tsum_indicator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:32:09.297494+00:00
-- url     : https://prove2.me/theorems/5b785767-60d3-5bb6-aa9d-e3a8ed495422
-- title:
--   G: tsum indicator
-- statement:
--   The G construction uses the tsum indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosU.lean#L57-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosU.lean#L57-L104

import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele PositivityTheory.Rg.BcB
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.tsum_indicator (hn : 1 ≤ n) (h : GA E n → ℝ≥0∞) (hh : LeftInv (latticeGL E n) h) (v : ℝ → ℝ≥0∞)
    (y : GA E n) :
    ∑' γ : latticeGL E n, (stdDom (ratGL E n).range).indicator (fun g => h g * v (lg g)) ((γ : GA E n) * y) =
      h y * ∑' m : ℤ, v (lg y + m * lg (splitCentre E n 1)) := by sorry

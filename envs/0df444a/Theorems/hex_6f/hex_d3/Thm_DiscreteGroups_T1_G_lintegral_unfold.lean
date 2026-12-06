-- Prove2me | Theorems.hex_6f.hex_d3.Thm_DiscreteGroups_T1_G_lintegral_unfold
-- name    : DiscreteGroups.T1.G.lintegral_unfold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:32:21.732967+00:00
-- url     : https://prove2.me/theorems/6fd3acb0-7dce-5730-a242-84cdd556bcc7
-- title:
--   G: lintegral unfold
-- statement:
--   The G construction uses the lintegral unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosU.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosU.lean#L106-L114

import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem DiscreteGroups.T1.G.lintegral_unfold (μ : Measure (GA E n)) [μ.IsMulLeftInvariant] (hn : 1 ≤ n) (h : GA E n → ℝ≥0∞)
    (hh : LeftInv (latticeGL E n) h) (hm : AEMeasurable h μ) (v : ℝ → ℝ≥0∞) (hv : Measurable v) :
    ∫⁻ g in stdDom (ratGL E n).range, h g * v (lg g) ∂μ =
      ∫⁻ q, h q.out * ∑' m : ℤ, v (lg q.out + m * lg (splitCentre E n 1)) ∂quotMeasure (latticeGL E n) μ := by sorry

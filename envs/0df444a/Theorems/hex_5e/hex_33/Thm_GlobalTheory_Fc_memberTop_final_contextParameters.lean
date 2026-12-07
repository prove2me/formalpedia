-- Prove2me | Theorems.hex_5e.hex_33.Thm_GlobalTheory_Fc_memberTop_final_contextParameters
-- name    : GlobalTheory.Fc.memberTop_final_contextParameters
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:25.831436+00:00
-- url     : https://prove2.me/theorems/5e33d553-b1e8-549e-a61f-d1a15b125ec1
-- title:
--   Fc: member Top final context Parameters
-- statement:
--   The Fc construction uses the member Top final context Parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberTopFinalContextParameters.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberTopFinalContextParameters.lean#L14-L23

import Mathlib
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesEqMassesOfUnfold
import Definitions.hex_71.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LayeredAutomorphicDataExistsOfTwoPassesStatement
import Definitions.hex_b8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayeredDataOfGoodScaleContextsStatement
import Definitions.hex_e6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberTopFinalContextParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Fc

theorem GlobalTheory.Fc.memberTop_final_contextParameters :
    StandardLattice.SiegelMassRatioCM → (∀ D : D7, StandardLattice.VolTie D → StandardLattice.VolumeRatio₂ D) →
    ∀ (KP : GroupRetwisting.BaseP) (Q Q' : V4.Slot) (QO : Par → ∀ D : D7, Obj D → Prop),
      GroupRetwisting.BaseCond KP → GroupRetwisting.FirstG KP Q → GroupRetwisting.ExportF KP Q → GroupRetwisting.SecondG KP Q Q' →
      (EvP fun κ K => ∀ β : BPt K, β.Is Q' → QO κ β.D β.O) →
      RecExP (fun κ => DQ.withQD (fun D O => κ.Pos → QO κ D O)) := by sorry

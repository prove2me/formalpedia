-- Prove2me | Theorems.hex_c5.hex_75.Thm_P2M_GlobalTheory_Unfold_AdmGlued_mem_localization_of_mem__122f45542814
-- name    : P2M_GlobalTheory_Unfold_AdmGlued_mem_localization_of_mem__122f45542814
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:09.28995+00:00
-- url     : https://prove2.me/theorems/c5753e8e-61df-511c-960e-7aa43f6cc087
-- title:
--   P2 M Global Theory Unfold Adm Glued mem localization of mem  122f45542814: P2 M Global Theory Unfold Adm Glued mem localization of mem  122f45542814
-- statement:
--   The P2 M Global Theory Unfold Adm Glued mem localization of mem  122f45542814 construction uses the P2 M Global Theory Unfold Adm Glued mem localization of mem  122f45542814 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedTermFrameAdmissibleIntegral.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedTermFrameAdmissibleIntegral.lean#L18-L20

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_fe.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometry
import Definitions.hex_e8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueFrameCongruencesUnitriangularIntegralStatement
import Definitions.hex_53.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedFrameCongruentUnitriangularAtPrimesStatement
import Definitions.hex_25.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedTermFrameAdmissibleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.AdmGlued

theorem P2M_GlobalTheory_Unfold_AdmGlued_mem_localization_of_mem__122f45542814 {D : D7} (P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)) {L : LV D} {x : (VS D).V}
    (hx : x ∈ L) : x ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal L) := by sorry

alias «GlobalTheory».«Unfold».«AdmGlued».«mem_localization_of_mem'» := P2M_GlobalTheory_Unfold_AdmGlued_mem_localization_of_mem__122f45542814

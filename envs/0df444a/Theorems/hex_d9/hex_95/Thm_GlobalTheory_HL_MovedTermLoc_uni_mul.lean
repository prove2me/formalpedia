-- Prove2me | Theorems.hex_d9.hex_95.Thm_GlobalTheory_HL_MovedTermLoc_uni_mul
-- name    : GlobalTheory.HL.MovedTermLoc.uni_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:57.178504+00:00
-- url     : https://prove2.me/theorems/d995949b-9c46-5215-b808-3f4c23f371b7
-- title:
--   Moved Term Loc: uni mul
-- statement:
--   The Moved Term Loc construction uses the uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsLocalTermAtPlace.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsLocalTermAtPlace.lean#L24-L38

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_b2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTermStatement
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_0c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameWitnessIntegralChangeStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_7f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermUnitaryMoveLocalTermStatement
import Definitions.hex_7b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryExtensionRationalIsometryStatement
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairGramInvariantUnchangedIsometryStatement
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibilityWitnessesCongrModThetaLocalStatement
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledUnitriangularChangeEqLocalImageStatement
import Definitions.hex_d5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsLocalTermAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MovedTermLoc

theorem GlobalTheory.HL.MovedTermLoc.uni_mul {R : Type} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (hA : Uni A) (hB : Uni B) :
    Uni (A * B) := by sorry

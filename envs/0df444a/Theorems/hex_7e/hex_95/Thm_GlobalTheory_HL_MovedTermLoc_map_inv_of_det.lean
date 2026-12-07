-- Prove2me | Theorems.hex_7e.hex_95.Thm_GlobalTheory_HL_MovedTermLoc_map_inv_of_det
-- name    : GlobalTheory.HL.MovedTermLoc.map_inv_of_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:56.461346+00:00
-- url     : https://prove2.me/theorems/7e959d8c-be81-54c6-968a-4f46938d7f6c
-- title:
--   Moved Term Loc: map inv of det
-- statement:
--   The Moved Term Loc construction uses the map inv of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsLocalTermAtPlace.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsLocalTermAtPlace.lean#L44-L48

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
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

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

theorem GlobalTheory.HL.MovedTermLoc.map_inv_of_det {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) : (A⁻¹).map f = (A.map f)⁻¹ := by sorry

-- Prove2me | Theorems.hex_8c.hex_8c.Thm_GlobalTheory_HL_GrpCoord_frame_mapLF
-- name    : GlobalTheory.HL.GrpCoord.frame_mapLF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:10:03.247542+00:00
-- url     : https://prove2.me/theorems/8c8c15e4-9535-5a88-88b9-39fa65fea785
-- title:
--   Grp Coord: frame map LF
-- statement:
--   The Grp Coord construction uses the frame map LF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnipotentGroupsLatticesGlobalCoordinates.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnipotentGroupsLatticesGlobalCoordinates.lean#L67-L72

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentConjIffOfUnitriangularIsometryStatement
import Definitions.hex_0c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnipotentFrameCorrespondsUnderIsometryStatement
import Definitions.hex_76.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRationalUnipotentOfLocalExtensionStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletionMovedLatticeEqLocalCoordinatesStatement
import Definitions.hex_c0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovesToDeterminesUnipotentFactorisationStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinates
import Theorems.hex_78.hex_15.Thm_GlobalTheory_FrameStep_frame_mapLF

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
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GrpCoord

theorem GlobalTheory.HL.GrpCoord.frame_mapLF (D : D7) {T : D.host.E} (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (F : LFlag (VS D) D.R.rS T) (b : Fin (D.R.rS + 1)) : frame (mapLF γ F) b = γ (frame F b) := by sorry

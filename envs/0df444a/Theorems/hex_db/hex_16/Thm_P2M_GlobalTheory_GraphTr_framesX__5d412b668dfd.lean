-- Prove2me | Theorems.hex_db.hex_16.Thm_P2M_GlobalTheory_GraphTr_framesX__5d412b668dfd
-- name    : P2M_GlobalTheory_GraphTr_framesX__5d412b668dfd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:22.104241+00:00
-- url     : https://prove2.me/theorems/db16ac27-681c-5138-b2b8-ae2c56bd0809
-- title:
--   P2 M Global Theory Graph Tr frames X  5d412b668dfd: P2 M Global Theory Graph Tr frames X  5d412b668dfd
-- statement:
--   The P2 M Global Theory Graph Tr frames X  5d412b668dfd construction uses the P2 M Global Theory Graph Tr frames X  5d412b668dfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalThetaGraphRationalIsometryMovedLattice.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalThetaGraphRationalIsometryMovedLattice.lean#L150-L159

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice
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
open GlobalTheory GlobalTheory.GraphTr
variable {D : D7}
variable {Z : LocDat D} {T T' : D.host.E} {F0 : LFlag (VS D) D.R.rS T} {F0' : LFlag (VS D) D.R.rS T'}
  {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS} {G : GFrames (placesOf Z) D.R.rS D.R.k}

theorem P2M_GlobalTheory_GraphTr_framesX__5d412b668dfd (c : GCoord Z F0 F0' FP G) (p : PlF D) (hB : (FP p).B.f = scaled Z p (frame F0')) :
    (G.S p).X' = ((locH Z p).X (scaled Z p (frame F0'))).map
      (c.c p).e.toLinearMap := by sorry

alias «GlobalTheory».«GraphTr».«framesX'» := P2M_GlobalTheory_GraphTr_framesX__5d412b668dfd

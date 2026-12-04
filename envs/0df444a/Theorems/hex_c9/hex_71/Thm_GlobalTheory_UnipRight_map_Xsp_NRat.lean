-- Prove2me | Theorems.hex_c9.hex_71.Thm_GlobalTheory_UnipRight_map_Xsp_NRat
-- name    : GlobalTheory.UnipRight.map_Xsp_NRat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:04:42.175751+00:00
-- url     : https://prove2.me/theorems/c971772c-cbe4-5479-8bd7-de669d314979
-- title:
--   Unip Right: map Xsp NRat
-- statement:
--   The Unip Right construction uses the map Xsp NRat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRightChangeMovesFlagComplement.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRightChangeMovesFlagComplement.lean#L21-L33

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_68.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRightChangeMovesFlagComplement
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
noncomputable section
open GlobalTheory GlobalTheory.UnipRight

theorem GlobalTheory.UnipRight.map_Xsp_NRat {D : D7} {T : D.host.E} (F : LFlag (VS D) D.R.rS T) (n : GV D) (hn : n ∈ NRat F) :
    (Xsp F).map (n : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp F := by sorry

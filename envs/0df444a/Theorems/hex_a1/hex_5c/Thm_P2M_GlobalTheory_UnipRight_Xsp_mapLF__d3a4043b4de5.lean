-- Prove2me | Theorems.hex_a1.hex_5c.Thm_P2M_GlobalTheory_UnipRight_Xsp_mapLF__d3a4043b4de5
-- name    : P2M_GlobalTheory_UnipRight_Xsp_mapLF__d3a4043b4de5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:52.744506+00:00
-- url     : https://prove2.me/theorems/a15c6bb7-7fd7-5c87-a00e-21e019c81811
-- title:
--   P2 M Global Theory Unip Right Xsp map LF  d3a4043b4de5: P2 M Global Theory Unip Right Xsp map LF  d3a4043b4de5
-- statement:
--   The P2 M Global Theory Unip Right Xsp map LF  d3a4043b4de5 construction uses the P2 M Global Theory Unip Right Xsp map LF  d3a4043b4de5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRightChangeMovesFlagComplement.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRightChangeMovesFlagComplement.lean#L35-L43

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

theorem P2M_GlobalTheory_UnipRight_Xsp_mapLF__d3a4043b4de5 {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
    (γ : S.V ≃ₗ[E] S.V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : LFlag S r T) :
    Xsp (mapLF γ F) = (Xsp F).map (γ : S.V →ₗ[E] S.V) := by sorry

alias «GlobalTheory».«UnipRight».«Xsp_mapLF'» := P2M_GlobalTheory_UnipRight_Xsp_mapLF__d3a4043b4de5

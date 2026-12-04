-- Prove2me | Theorems.hex_9d.hex_ea.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryProducts_piU_mul_inv_apply
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.piU_mul_inv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:32:30.357188+00:00
-- url     : https://prove2.me/theorems/9deaa685-4e04-59f6-881a-ece22143a3f5
-- title:
--   Class Frame Unitary Products: pi U mul inv apply
-- statement:
--   The Class Frame Unitary Products construction uses the pi U mul inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean#L21-L27

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.piU_mul_inv_apply (u : D.what₂.Word) {s : X.B.I.Ginf} (hs : s ∈ X.SinfU u) (y : X.Vpi u) :
    X.piU u s (X.piU u s⁻¹ y) = y := by sorry

-- Prove2me | Theorems.hex_78.hex_eb.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryProducts_frame_alg
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.frame_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:54:17.259143+00:00
-- url     : https://prove2.me/theorems/78ebc348-c540-51ef-834b-991cccdd915f
-- title:
--   Class Frame Unitary Products: frame alg
-- statement:
--   The Class Frame Unitary Products construction uses the frame alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean#L29-L38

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

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.frame_alg (u u' : D.what₂.Word) {h h' : X.B.I.Ginf} (hh : h ∈ X.SinfU u) (hh' : h' ∈ X.SinfU u')
    (O V : X.Vpi u' →L[ℂ] X.Vpi u) (c : ℂ)
    (hE : (X.piU u h⁻¹).comp (O.comp (X.piU u' h')) = c • V) :
    O = c • ((X.piU u h).comp (V.comp (X.piU u' h'⁻¹))) := by sorry

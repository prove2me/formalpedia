-- Prove2me | Theorems.hex_87.hex_cc.Thm_Formalism_MainNotions_Pf14_frames_of
-- name    : Formalism.MainNotions.Pf14.frames_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:30.996417+00:00
-- url     : https://prove2.me/theorems/87ccc6ce-947d-5c3e-9968-33c98bfc9b6c
-- title:
--   Pf14: frames of
-- statement:
--   The Pf14 construction uses the frames of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FramesOf.lean#L25-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FramesOf.lean#L25-L56

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.Pf14.frames_of {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r L₁ L₂ : ℕ) (de h x : ℝ) (hn : Even n')
    (hr : 2 ≤ r) (hL1 : 1 ≤ L₁) (hO : tableLineDegreeFive.OrbitHyp n' TT r L₁ L₂ de h x) :
    ∃ F : Frames n' r, FramesOK TT L₁ L₂ (orbitWindowCount r de h x) (goodG' r de h x) F := by sorry

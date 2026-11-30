-- Prove2me | Theorems.hex_58.hex_bf.Thm_P2M_Formalism_MainNotions_Pf14_fr_mono__28b76083ed8b
-- name    : P2M_Formalism_MainNotions_Pf14_fr_mono__28b76083ed8b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:13.346237+00:00
-- url     : https://prove2.me/theorems/58bf9f6b-9512-532b-9104-d70c8bb9ba8c
-- title:
--   P2 M Formalism Main Notions Pf14 fr mono  28b76083ed8b: P2 M Formalism Main Notions Pf14 fr mono  28b76083ed8b
-- statement:
--   The P2 M Formalism Main Notions Pf14 fr mono  28b76083ed8b construction uses the P2 M Formalism Main Notions Pf14 fr mono  28b76083ed8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EvensBeforePairwise.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EvensBeforePairwise.lean#L38-L42

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_7f.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EvensBeforePairwise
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
variable {n' r : ℕ} [NeZero n']

theorem P2M_Formalism_MainNotions_Pf14_fr_mono__28b76083ed8b {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) : ∀ i, i < r → F.fr j 0 ≤ F.fr j i := by sorry

alias «Formalism».«MainNotions».«Pf14».«fr_mono'» := P2M_Formalism_MainNotions_Pf14_fr_mono__28b76083ed8b

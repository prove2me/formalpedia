-- Prove2me | Theorems.hex_58.hex_8e.Thm_P2M_Formalism_MainNotions_DIV_HookProducts_RBCompl3_nuRow_head__9923575e59a7
-- name    : P2M_Formalism_MainNotions_DIV_HookProducts_RBCompl3_nuRow_head__9923575e59a7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:22:03.114343+00:00
-- url     : https://prove2.me/theorems/588e9d05-302b-5133-8803-a2fff7abbd56
-- title:
--   P2 M Formalism Main Notions DIV Hook Products RBCompl3 nu Row head  9923575e59a7: P2 M Formalism Main Notions DIV Hook Products RBCompl3 nu Row head  9923575e59a7
-- statement:
--   The P2 M Formalism Main Notions DIV Hook Products RBCompl3 nu Row head  9923575e59a7 construction uses the P2 M Formalism Main Notions DIV Hook Products RBCompl3 nu Row head  9923575e59a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L46-L50

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem P2M_Formalism_MainNotions_DIV_HookProducts_RBCompl3_nuRow_head__9923575e59a7 (D : D7) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (r : ℕ) (hk : r < D.R.k) :
    DV.nuRow D u j τ r = (((D.hcW u τ).u ⟨r, hk⟩ : ℚ) : ℝ) + DV.wSz D j τ -
      (((D.R.N (j - 1) : ℝ) + D.R.N j - 1 - 2 * (r : ℝ)) / 2) := by sorry

alias «Formalism».«MainNotions».«DIV».«HookProducts».«RBCompl3».«nuRow_head'» := P2M_Formalism_MainNotions_DIV_HookProducts_RBCompl3_nuRow_head__9923575e59a7

-- Prove2me | Theorems.hex_84.hex_be.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_posS_split
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.posS_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:42:35.307178+00:00
-- url     : https://prove2.me/theorems/84be5fc4-03f3-54d0-8b91-e161ee4d4dfc
-- title:
--   T: pos S split
-- statement:
--   The T construction uses the pos S split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L29-L31

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.posS_split (la : Fin (r + K) → ℤ) :
    posS la = ∑ c : Fin r, max (la (Fin.castAdd K c)) 0 + ∑ c : Fin K, max (la (Fin.natAdd r c)) 0 := by sorry

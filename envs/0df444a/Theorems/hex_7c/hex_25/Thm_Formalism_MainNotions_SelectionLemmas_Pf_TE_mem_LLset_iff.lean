-- Prove2me | Theorems.hex_7c.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_mem_LLset_iff
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.TE.mem_LLset_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:23.198084+00:00
-- url     : https://prove2.me/theorems/7c25dd09-99aa-5671-860a-6e33e6a2d27b
-- title:
--   TE: mem LLset iff
-- statement:
--   The TE construction uses the mem LLset iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean#L251-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean#L251-L263

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}

theorem Formalism.MainNotions.SelectionLemmas.Pf.TE.mem_LLset_iff (hV : F.Valid L₁ N₁) (x : ℤ) :
    x ∈ F.LLset j ↔ x ∈ F.letters j ∧ ¬ F.IsW j x ∧ x < F.fr j 0 := by sorry

-- Prove2me | Theorems.hex_aa.hex_c8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_exists_nonW
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.exists_nonW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:45:32.284128+00:00
-- url     : https://prove2.me/theorems/aac8a91c-4643-5b72-a8e5-54d371fcf665
-- title:
--   Pf: exists non W
-- statement:
--   The Pf construction uses the exists non W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L222-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L222-L231

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.exists_nonW [NeZero r] (hV : F.Valid L₁ N₁) (t : Fin n') (ht : t ∈ F.TT) :
    ∃ j : ℤ, ∃ x ∈ F.letters j, ¬ F.IsW j x ∧ posOf n' x = t := by sorry

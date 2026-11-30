-- Prove2me | Theorems.hex_6b.hex_2b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_card_nonW
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_card_nonW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:35.437124+00:00
-- url     : https://prove2.me/theorems/6b2b20f2-3715-5c56-9a97-9a6791acc0b6
-- title:
--   Pf: sum card non W
-- statement:
--   The Pf construction uses the sum card non W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L246-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L246-L272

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_card_nonW [NeZero r] (hV : F.Valid L₁ N₁) :
    ∑ j ∈ Finset.range F.J, (nonW F (j : ℤ)).card ≤ F.TT.card := by sorry

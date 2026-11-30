-- Prove2me | Theorems.hex_99.hex_8c.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_map_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_map_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:03:33.116593+00:00
-- url     : https://prove2.me/theorems/998cef51-da7c-532d-8e55-4a710167af2b
-- title:
--   Pf: sum map le
-- statement:
--   The Pf construction uses the sum map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L20-L25

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
open Classical

theorem Formalism.MainNotions.flipOneThree.Pf.sum_map_le {α β : Type*} (S : Finset α) (S' : Finset β) (φ : α → β) (hinj : Set.InjOn φ S)
    (hmap : ∀ x ∈ S, φ x ∈ S') (g : β → ℝ) (hg : ∀ y ∈ S', 0 ≤ g y) :
    ∑ x ∈ S, g (φ x) ≤ ∑ y ∈ S', g y := by sorry

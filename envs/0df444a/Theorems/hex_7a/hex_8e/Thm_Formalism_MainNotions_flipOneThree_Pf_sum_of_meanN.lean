-- Prove2me | Theorems.hex_7a.hex_8e.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_of_meanN
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_of_meanN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:03:16.000458+00:00
-- url     : https://prove2.me/theorems/7a8edb42-2d0d-5b47-99dc-31d264508c02
-- title:
--   Pf: sum of mean N
-- statement:
--   The Pf construction uses the sum of mean N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L94-L101

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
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

theorem Formalism.MainNotions.flipOneThree.Pf.sum_of_meanN {ι : Type} [Fintype ι] [DecidableEq ι] (Sa Sb : Finset ℕ) (f : (ι → ℕ) → (ι → ℕ) → ℝ) (M : ℝ)
    (ha : 0 < Sa.card) (hb : 0 < Sb.card) (h : meanN Sa Sb f ≤ M) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => Sa), ∑ B ∈ Fintype.piFinset (fun _ : ι => Sb), f A B ≤
      M * ((Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι) := by sorry

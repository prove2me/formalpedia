-- Prove2me | Theorems.hex_59.hex_34.Thm_Formalism_MainNotions_flipOneThree_Pf_dimV_flat
-- name    : Formalism.MainNotions.flipOneThree.Pf.dimV_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:02.397647+00:00
-- url     : https://prove2.me/theorems/59348cf9-3d03-5fad-a4ba-02986e85651a
-- title:
--   Pf: dim V flat
-- statement:
--   The Pf construction uses the dim V flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L121-L126

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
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

theorem Formalism.MainNotions.flipOneThree.Pf.dimV_flat (hW : WeylV) {p n' : ℕ} (R : RS p n') (mm : ℕ) {TT : Finset (Fin n')} (A B : TT → ℕ) :
    ((dimV R.Kf (flatW (mm + 1) A B) : ℕ) : ℚ) = ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℚ) := by sorry

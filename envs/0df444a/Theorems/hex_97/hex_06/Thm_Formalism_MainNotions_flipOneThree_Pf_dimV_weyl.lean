-- Prove2me | Theorems.hex_97.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_dimV_weyl
-- name    : Formalism.MainNotions.flipOneThree.Pf.dimV_weyl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:21.191347+00:00
-- url     : https://prove2.me/theorems/9706d894-16f8-5609-8711-a9cff08fedb5
-- title:
--   Pf: dim V weyl
-- statement:
--   The Pf construction uses the dim V weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L109-L114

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

theorem Formalism.MainNotions.flipOneThree.Pf.dimV_weyl (hW : WeylV) {p n' : ℕ} (R : RS p n') (mm : ℕ) (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ)
    (hdom : IsDominant lam0) :
    ((dimV R.Kf lam0 : ℕ) : ℚ) = ∏ s : Fin n', weylDim (mm + 2) (lamAt lam0 s) := by sorry

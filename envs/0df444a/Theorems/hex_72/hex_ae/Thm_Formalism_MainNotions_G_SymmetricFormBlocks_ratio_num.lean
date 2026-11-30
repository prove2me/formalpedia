-- Prove2me | Theorems.hex_72.hex_ae.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_ratio_num
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.ratio_num
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:55:17.730149+00:00
-- url     : https://prove2.me/theorems/72ae9c2b-436d-5d08-b341-c020f5c8605d
-- title:
--   Symmetric Form Blocks: ratio num
-- statement:
--   The Symmetric Form Blocks construction uses the ratio num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RatioConditionOfSegFacts.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RatioConditionOfSegFacts.lean#L9-L26

import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.ratio_num (x y r : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (h : (r : ℝ) * ((y : ℝ) - x) ≤ 3 * x) :
    (((y + r).choose r : ℕ) : ℝ) ≤ Real.exp 3 * (((x + r).choose r : ℕ) : ℝ) := by sorry

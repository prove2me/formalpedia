-- Prove2me | Theorems.hex_94.hex_a8.Thm_Formalism_CountingSumsFrames_weylDim_hwt
-- name    : Formalism.CountingSumsFrames.weylDim_hwt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:07:09.351855+00:00
-- url     : https://prove2.me/theorems/94a8dece-2209-4091-becb-e14c045bb128
-- title:
--   Counting Sums Frames: weyl Dim hwt
-- statement:
--   The Counting Sums Frames construction uses the weyl Dim hwt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/WeylDimPosOfAntitone.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/WeylDimPosOfAntitone.lean#L50-L57

import Definitions.hex_a1.hex_e9.Def_Formalism_PolynomialDimension_DigitClassSize
import Definitions.hex_b4.hex_f6.Def_Formalism_PolynomialDimension_MultinomialDepth_WeylDimPosOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Finset
open Formalism Formalism.CountingSumsFrames

theorem Formalism.CountingSumsFrames.weylDim_hwt (m A B : ℕ) : (weylDim (m + 2) (hwt m A B) : ℝ) =
    (∏ j : Fin m, ((A : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1)) *
    (∏ j : Fin m, ((B : ℝ) + (m : ℝ) - ((j : ℕ) : ℝ)) / ((m : ℝ) - ((j : ℕ) : ℝ))) *
    (((A : ℝ) + B + m + 1) / ((m : ℝ) + 1)) := by sorry

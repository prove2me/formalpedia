-- Prove2me | Theorems.hex_d6.hex_be.Thm_Formalism_CountingSumsFrames_harmonic_level_count_rec
-- name    : Formalism.CountingSumsFrames.harmonic_level_count_rec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:41:59.121193+00:00
-- url     : https://prove2.me/theorems/d6be7489-2e89-412d-a6d7-a0651b7c9b8b
-- title:
--   Counting Sums Frames: harmonic level count rec
-- statement:
--   The Counting Sums Frames construction uses the harmonic level count rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/HarmonicLevelCountRec.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/HarmonicLevelCountRec.lean#L29-L44

import Definitions.hex_a1.hex_e9.Def_Formalism_PolynomialDimension_DigitClassSize
import Definitions.hex_59.hex_b1.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicLevelCountRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.CountingSumsFrames

theorem Formalism.CountingSumsFrames.harmonic_level_count_rec (k' : ℕ) : ∀ A B : ℕ,
    ∑ j ∈ range (min A B + 1), dimHar k' (A - j) (B - j) = dimPol k' A * dimPol k' B
  := by sorry

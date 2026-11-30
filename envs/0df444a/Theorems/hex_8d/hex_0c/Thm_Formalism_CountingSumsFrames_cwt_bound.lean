-- Prove2me | Theorems.hex_8d.hex_0c.Thm_Formalism_CountingSumsFrames_cwt_bound
-- name    : Formalism.CountingSumsFrames.cwt_bound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:38:06.023031+00:00
-- url     : https://prove2.me/theorems/8d0c20a9-90b9-4e3c-b75c-e7d178185e4f
-- title:
--   Counting Sums Frames: cwt bound
-- statement:
--   The Counting Sums Frames construction uses the cwt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/WeylDimPosOfAntitone.lean#L91-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/WeylDimPosOfAntitone.lean#L91-L148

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

theorem Formalism.CountingSumsFrames.cwt_bound (m A c B : ℕ) (μ : Fin m → ℤ) (hμ : Antitone μ) (h0 : ∀ i, 0 ≤ μ i ∧ μ i ≤ c)
    (t : ℝ) (ht : 0 ≤ t) (hA : (c : ℝ) ≤ t * A) (hB : (c : ℝ) ≤ t * B) :
    0 ≤ (weylDim (m + 2) (cwt m A c B μ) : ℝ) ∧
    (weylDim (m + 2) (cwt m A c B μ) : ℝ) ≤
      (1 + t) ^ (2 * m + 1) * ((weylDim m μ : ℝ) * (weylDim (m + 2) (hwt m A B) : ℝ)) := by sorry

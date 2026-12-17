-- Prove2me | Theorems.hex_ac.hex_01.Thm_Sublemma_MO_mo_280908
-- name    : Sublemma.MO.mo_280908
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:07.013484+00:00
-- url     : https://prove2.me/theorems/ac01d38a-480c-5c21-bd7c-0237b9ccac1f
-- title:
--   Inverting a cross-ratio by swapping two points
-- statement:
--   # Inverting a cross-ratio by swapping two points
--   The question states that permutations of four points can transform a
--   cross-ratio into its reciprocal. With the convention below, swapping the
--   first two points does so, provided the displayed denominator factors are
--   nonzero. This is stated for rational points.
--
--   Source: https://mathoverflow.net/questions/280908
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/280908

import Mathlib
import Definitions.hex_b3.hex_96.Def_Sublemma_Rem_mo_280908

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_280908 : ∀ a b c d : ℚ, a ≠ c → b ≠ d → a ≠ d → b ≠ c →
    cr a b c d * cr b a c d = 1 := by sorry
end Sublemma.MO

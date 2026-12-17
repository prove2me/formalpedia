-- Prove2me | Theorems.hex_d8.hex_ad.Thm_Sublemma_MO_mo_336383
-- name    : Sublemma.MO.mo_336383
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:42.241482+00:00
-- url     : https://prove2.me/theorems/d8ad2183-bac2-5b74-a79b-33d2a15eca0c
-- title:
--   Longest run of consecutive integers as contiguous sums of a short sequence
-- statement:
--   # Longest run of consecutive integers as contiguous sums of a short sequence
--   The question defines an n-good sequence of length k as a sequence A = (a_1, ..., a_k) such
--   that every integer m with 1 <= m <= n is the sum of some contiguous block a_i + ... + a_j, and
--   lets g(k) be the largest n for which an n-good sequence of length k exists. It reports, "as best
--   I can tell", g(1) = 1, g(2) = 3, g(3) = 6, g(4) = 9.
--
--   The question does not say what the entries are; this file takes them to be POSITIVE integers
--   (natural numbers a_t >= 1), the reading under which the reported values are correct (they are
--   also confirmed by brute force). The file formalizes exactly these four reported values, stating
--   that g(k) is the greatest n for which an n-good sequence of length k with positive entries
--   exists, for k = 1, 2, 3, 4. The questions about computing f(n), g(k) in general or about closed
--   formulas are NOT formalized.
--
--   Source: https://mathoverflow.net/questions/336383
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/336383

import Mathlib
import Definitions.hex_9a.hex_52.Def_Sublemma_Rem_mo_336383

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_336383 :
    IsGreatest {n | Achievable 1 n} 1 ∧ IsGreatest {n | Achievable 2 n} 3 ∧
    IsGreatest {n | Achievable 3 n} 6 ∧ IsGreatest {n | Achievable 4 n} 9 := by sorry
end Sublemma.MO

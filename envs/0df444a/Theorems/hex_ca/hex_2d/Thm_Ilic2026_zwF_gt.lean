-- Prove2me | Theorems.hex_ca.hex_2d.Thm_Ilic2026_zwF_gt
-- name    : Ilic2026.zwF_gt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:02:18.197555+00:00
-- url     : https://prove2.me/theorems/ca2da47b-623e-5548-804b-8a13f0d3f9a5
-- title:
--   $f(n)>n/4$ for $n\ge3$
-- statement:
--   For every $n\ge3$, $f(n)>n/4$, so Conjecture 3 implies Conjecture 4 for $n\ge3$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Section 1, after Conjecture 1.3

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem zwF_gt (n : ℕ) (hn : 3 ≤ n) : (n : ℝ) / 4 < zwF n := by sorry

end Ilic2026

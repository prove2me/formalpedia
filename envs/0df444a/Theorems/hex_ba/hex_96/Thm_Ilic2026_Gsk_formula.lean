-- Prove2me | Theorems.hex_ba.hex_96.Thm_Ilic2026_Gsk_formula
-- name    : Ilic2026.Gsk_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:30.363481+00:00
-- url     : https://prove2.me/theorems/ba96ed6d-3a95-5513-b2a1-7c52a0527bcc
-- title:
--   Proposition 3.3: closed formula for $R(G_{s,k})/t$
-- statement:
--   For $s,k\ge1$, with $t=sk$, $a=t-1+3k$, $b=4k$: $R(G_{s,k})/t=\frac{t-1}{2a}+\frac{3(3k-1)}{8k}+\frac{3k}{\sqrt{ab}}+\frac{3}{\sqrt b}$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Proposition 3.3

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem Gsk_formula (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    let t : ℝ := s * k
    let a : ℝ := t - 1 + 3 * k
    let b : ℝ := 4 * k
    randic (Gsk s k) / t =
      (t - 1) / (2 * a) + 3 * (3 * k - 1) / (8 * k) + 3 * k / Real.sqrt (a * b) + 3 / Real.sqrt b := by sorry

end Ilic2026

-- Prove2me | Theorems.hex_53.hex_1a.Thm_Ilic2026_Gsk_randic_lt
-- name    : Ilic2026.Gsk_randic_lt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:54.71238+00:00
-- url     : https://prove2.me/theorems/531a2120-5963-581f-8eec-3130ea4a2e60
-- title:
--   Theorem 1.5, inequality: $R(G_{s,k})<7sk/4$
-- statement:
--   For positive integers $s,k$ with $1/\sqrt s+1/\sqrt k\le1/12$: $R(G_{s,k})<7sk/4$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Theorem 1.5, proof

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem Gsk_randic_lt (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    randic (Gsk s k) < 7 * (s * k : ℝ) / 4 := by sorry

end Ilic2026

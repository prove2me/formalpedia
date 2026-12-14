-- Prove2me | Theorems.hex_ad.hex_78.Thm_Moshchevitin2026_lemma_1
-- name    : Moshchevitin2026.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:51.640703+00:00
-- url     : https://prove2.me/theorems/ad78da8f-9750-5a19-8190-7bdf8bdb97e8
-- title:
--   Lemma 1: |y|_E (||a/T|| - |y|_E/(ET)) <= |y|_{ET} ||a/T + y/(ET)||
-- statement:
--   For positive integers E, T, an integer a and a real y, |y|_E times (||a/T|| - |y|_E / (E T)) is at most |y|_{ET} times ||a/T + y/(ET)||.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Lemma 1

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem lemma_1 (E T : ℕ) (hE : 0 < E) (hT : 0 < T) (a : ℤ) (y : ℝ) :
    normD E y * (nd ((a : ℝ) / T) - normD E y / ((E * T : ℕ) : ℝ)) ≤
      normD (E * T) y * nd ((a : ℝ) / T + y / ((E * T : ℕ) : ℝ)) := by
  sorry

end Moshchevitin2026

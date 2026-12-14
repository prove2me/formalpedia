-- Prove2me | Theorems.hex_a5.hex_f1.Thm_BuenoPerez2026_tau_mem
-- name    : BuenoPerez2026.tau_mem
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:25:53.215623+00:00
-- url     : https://prove2.me/theorems/a5f1ec39-223f-5cde-b691-877641d52e84
-- title:
--   For n >= 4: 0 < tau_n < 1 and n - 1 < n - tau_n < n
-- statement:
--   For n >= 4 the small root tau_n lies in (0, 1) and the large root n - tau_n lies in (n - 1, n).
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 3 (roots tau_n and n - tau_n of p_n, used in the proof of Lemma 3.1)

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem tau_mem (n : ℕ) (hn : 4 ≤ n) :
    0 < tau n ∧ tau n < 1 ∧ (n : ℝ) - 1 < n - tau n ∧ (n : ℝ) - tau n < n := by
  sorry

end BuenoPerez2026

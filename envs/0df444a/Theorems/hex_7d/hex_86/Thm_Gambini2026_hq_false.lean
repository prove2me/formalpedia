-- Prove2me | Theorems.hex_7d.hex_86.Thm_Gambini2026_hq_false
-- name    : Gambini2026.hq_false
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:27:49.391057+00:00
-- url     : https://prove2.me/theorems/7d8650f5-5bc5-51a5-8e8d-a1ebe4811eaa
-- title:
--   The Hong and Qiu formula (14) is false
-- statement:
--   It is not true that for every odd prime p, even k with k not divisible by p - 1, and indices satisfying (13), v_p(s(a p^n, a p^n - k)) = n + v_p(B_res).
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Section 4

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem hq_false :
    ¬ ∀ p a n k : ℕ, p.Prime → p ≠ 2 → Even k → res p k ≠ 0 → HQAdmissible p a n k →
      HQPredicts p a n k := by
  sorry

end Gambini2026

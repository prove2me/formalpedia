-- Prove2me | Theorems.hex_84.hex_f2.Thm_Young_Hybrid_card_primes_dvd_mul_log_le
-- name    : Young.Hybrid.card_primes_dvd_mul_log_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:02.761539+00:00
-- url     : https://prove2.me/theorems/84f2d99f-5caf-5f8c-9892-40534fba75c9
-- title:
--   Few large primes divide n
-- statement:
--   At most $log n / log P$ primes $\ge  P$ divide $n \ge  1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L24-L38

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.card_primes_dvd_mul_log_le (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime) {P : ℝ}
    (hP : 1 < P) (hpP : ∀ p ∈ Ps, P ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ((Ps.filter (· ∣ n)).card : ℝ) * Real.log P ≤ Real.log n := by sorry

-- Prove2me | Theorems.hex_d2.hex_60.Thm_BealCycle19_ell17_q13_universal_kill_d3
-- name    : BealCycle19.ell17_q13_universal_kill_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:27:01.404787+00:00
-- url     : https://prove2.me/theorems/d260a85b-e942-58d8-9599-39d2d99ba5fd
-- title:
--   Ell17 q13 universal kill d3: ! ### Theorem 7: Universal q = 13 Kill of ell = 17 on N = 243
-- statement:
--   ! ### Theorem 7: Universal q = 13 Kill of ell = 17 on N = 243
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle19.ell17_q13_universal_kill_d3` from `BealCycle19.lean` (`ARR-2026-7H51110RDQ844TMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "145-Dimensional 8-Prime CRT Resultants on S_2(Gamma_0(1323))+, Complete All-Prime Resolution of x^{ell*r} + y^{ell*s} = 7^k z^3 (ell >= 11) and x^{ell*r} + y^{e", AIRR.SCIENCE record ARR-2026-7H51110RDQ844TMA, https://airr.science/papers/ARR-2026-7H51110RDQ844TMA/ — BealCycle19.lean#L193-L208

theorem BealCycle19.ell17_q13_universal_kill_d3 (a13 : Int)
    (hhasse : a13 * a13 ≤ 52) (htors : (14 - a13) % 3 = 0) :
    a13 % 17 ≠ 0 ∧ (14 : Int) % 17 ≠ 0 ∧ (-14 : Int) % 17 ≠ 0 := by sorry

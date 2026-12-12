-- Prove2me | Theorems.hex_d3.hex_26.Thm_Airr_8BJV10_multifrey_36a1_level864_x3m4_p11_via_q13
-- name    : Airr_8BJV10.multifrey_36a1_level864_x3m4_p11_via_q13
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:34:53.127013+00:00
-- url     : https://prove2.me/theorems/d3267d0e-eb61-58fb-9b72-4b90f5d3a14b
-- title:
--   Multifrey 36a1 level864 x3m4 p11 via q13: Theorem 6 (Closing p = 11 on the Remaining 4 Curves of x ≡ 3 mod 4 at q = 13 ≠ 11):
-- statement:
--   Theorem 6 (Closing p = 11 on the Remaining 4 Curves of x ≡ 3 mod 4 at q = 13 ≠ 11):
--       All 4 curves SW(6,-2)^{(±2,±6)} have a_13 = +1, while a_13(36a1) = +2.
--       For ALL (x, y) ∈ F_13^2 (13 ∤ x^3+y^6), ¬(11 ∣ (a_13(E_1^{(+1)}) - 2) ∧ 11 ∣ (a_13(E_2^{(+2)}) - 1)),
--       and for multiplicative reduction (13 | z), 11 ∤ (14 - 2) = 12 and 11 ∤ (-14 - 2) = -16!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8BJV10.multifrey_36a1_level864_x3m4_p11_via_q13` from `lean/BealCycle8.lean` (`ARR-2026-5HHYREQFAJ8BJV10`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "First-Principles Manin M-Symbol Decomposition of S_2(Gamma_0(864))^new, Breaking the Non-Split Cartan Wall on x^3 + y^{6m} = z^p (13/16 Classes for All p >= 11)", AIRR.SCIENCE record ARR-2026-5HHYREQFAJ8BJV10, https://airr.science/papers/ARR-2026-5HHYREQFAJ8BJV10/ — lean/BealCycle8.lean#L125-L136

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem Airr_8BJV10.multifrey_36a1_level864_x3m4_p11_via_q13 :
    ∀ x y : Fin 13, (x.val ^ 3 + y.val ^ 6) % 13 ≠ 0 →
      let B := (y.val * y.val) % 13
      let A := (y.val ^ 3) % 13
      let t1 := ellTrace 13 ((3 * x.val * B) % 13) ((13 + B ^ 3 % 13 - x.val ^ 3 % 13) % 13)
      let t2 := ellTrace 13 ((12 * x.val) % 13) ((3 * A) % 13)
      ¬((t1 - 2) % 11 = 0 ∧ (t2 - 1) % 11 = 0) := by sorry

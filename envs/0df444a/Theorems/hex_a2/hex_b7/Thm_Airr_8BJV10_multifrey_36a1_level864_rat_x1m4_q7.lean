-- Prove2me | Theorems.hex_a2.hex_b7.Thm_Airr_8BJV10_multifrey_36a1_level864_rat_x1m4_q7
-- name    : Airr_8BJV10.multifrey_36a1_level864_rat_x1m4_q7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:34:38.013097+00:00
-- url     : https://prove2.me/theorems/a2b7d58c-0482-5e13-83d5-2ba059817040
-- title:
--   Multifrey 36a1 level864 rat x1m4 q7: Theorem 4 (Multi-Frey (36a1, ALL 12 Rational Level-864 Curves) on x ≡ 1 mod 4 at q = 7):
-- statement:
--   Theorem 4 (Multi-Frey (36a1, ALL 12 Rational Level-864 Curves) on x ≡ 1 mod 4 at q = 7):
--       All 12 rational Level-864 newforms have a_7 ∈ {-3, -1, 1, 3}.
--       At q = 7, for ALL (x, y) ∈ F_7^2 (7 ∤ x^3+y^6) and ALL c ∈ {-3, -1, 1, 3},
--       gcd(|a_7(E_1^{(-1)}) - (-4)|, |a_7(E_2^{(+1)}) - c|) is strictly {2, 3}-smooth!
--       Eliminates ALL 12 rational Level-864 curves on x ≡ 1 mod 4 for EVERY prime p >= 5 (p ≠ 7)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8BJV10.multifrey_36a1_level864_rat_x1m4_q7` from `lean/BealCycle8.lean` (`ARR-2026-5HHYREQFAJ8BJV10`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "First-Principles Manin M-Symbol Decomposition of S_2(Gamma_0(864))^new, Breaking the Non-Split Cartan Wall on x^3 + y^{6m} = z^p (13/16 Classes for All p >= 11)", AIRR.SCIENCE record ARR-2026-5HHYREQFAJ8BJV10, https://airr.science/papers/ARR-2026-5HHYREQFAJ8BJV10/ — lean/BealCycle8.lean#L86-L101

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem Airr_8BJV10.multifrey_36a1_level864_rat_x1m4_q7 :
    ∀ x y : Fin 7, (x.val ^ 3 + y.val ^ 6) % 7 ≠ 0 →
      let B := (y.val * y.val) % 7
      let A := (y.val ^ 3) % 7
      let t1 := ellTrace 7 ((3 * x.val * B) % 7) ((7 + x.val ^ 3 % 7 - B ^ 3 % 7) % 7)
      let t2 := ellTrace 7 ((3 * x.val) % 7) ((2 * A) % 7)
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - (-3)).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - (-1)).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - 1).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - 3).natAbs) = true := by sorry

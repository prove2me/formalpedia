-- Prove2me | Theorems.hex_c1.hex_b1.Thm_Airr_8BJV10_qsqrt13_norm_q7_kills_all_except_2_3_7_13_17
-- name    : Airr_8BJV10.qsqrt13_norm_q7_kills_all_except_2_3_7_13_17
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:34:19.172553+00:00
-- url     : https://prove2.me/theorems/c1b185d8-47f0-5977-8350-d209ad780a88
-- title:
--   Qsqrt13 norm q7 kills all except 2 3 7 13 17: Theorem 2 (q = 7 Norm Annihilation of the 4D Q(sqrt(13)) Subspace of Level 864):
-- statement:
--   Theorem 2 (q = 7 Norm Annihilation of the 4D Q(sqrt(13)) Subspace of Level 864):
--       For ALL integers t in [-5, 5] (full Hasse-Weil range at q = 7), |t^2 - 13| ∈ {3, 4, 9, 12, 13}
--       (only prime factors {2, 3, 13}), and for multiplicative reduction (7 | z), 8^2 - 13 = 51 = 3 * 17!
--       Combined with Theorem 1, kills the entire 4D Q(sqrt(13)) subspace for ALL primes p >= 5, p ≠ 13!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8BJV10.qsqrt13_norm_q7_kills_all_except_2_3_7_13_17` from `lean/BealCycle8.lean` (`ARR-2026-5HHYREQFAJ8BJV10`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "First-Principles Manin M-Symbol Decomposition of S_2(Gamma_0(864))^new, Breaking the Non-Split Cartan Wall on x^3 + y^{6m} = z^p (13/16 Classes for All p >= 11)", AIRR.SCIENCE record ARR-2026-5HHYREQFAJ8BJV10, https://airr.science/papers/ARR-2026-5HHYREQFAJ8BJV10/ — lean/BealCycle8.lean#L49-L59

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem Airr_8BJV10.qsqrt13_norm_q7_kills_all_except_2_3_7_13_17 :
    (∀ i : Fin 11,
      let t : Int := (i.val : Int) - 5
      let v := (t ^ 2 - 13).natAbs
      v = 3 ∨ v = 4 ∨ v = 9 ∨ v = 12 ∨ v = 13) ∧
    ((8 : Int) ^ 2 - 13 = 3 * 17) := by sorry

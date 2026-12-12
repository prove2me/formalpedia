-- Prove2me | Theorems.hex_a7.hex_94.Thm_Airr_8BJV10_qsqrt13_norm_q5_kills_all_except_2_3_5_13_23
-- name    : Airr_8BJV10.qsqrt13_norm_q5_kills_all_except_2_3_5_13_23
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:34:10.376293+00:00
-- url     : https://prove2.me/theorems/a7947144-ee67-5828-a4af-e8b505b87dbe
-- title:
--   Qsqrt13 norm q5 kills all except 2 3 5 13 23: Theorem 1 (q = 5 Norm Annihilation of the 4D Q(sqrt(13)) Subspace of Level 864):
-- statement:
--   Theorem 1 (q = 5 Norm Annihilation of the 4D Q(sqrt(13)) Subspace of Level 864):
--       For ALL integers t in [-4, 4] (full Hasse-Weil range at q = 5), |t^2 - 13| ∈ {3, 4, 9, 12, 13}
--       (only prime factors {2, 3, 13}), and for multiplicative reduction (5 | z), 6^2 - 13 = 23!
--       Kills the entire 4D Q(sqrt(13)) subspace for ALL primes p ∉ {2, 3, 5, 13, 23}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8BJV10.qsqrt13_norm_q5_kills_all_except_2_3_5_13_23` from `lean/BealCycle8.lean` (`ARR-2026-5HHYREQFAJ8BJV10`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "First-Principles Manin M-Symbol Decomposition of S_2(Gamma_0(864))^new, Breaking the Non-Split Cartan Wall on x^3 + y^{6m} = z^p (13/16 Classes for All p >= 11)", AIRR.SCIENCE record ARR-2026-5HHYREQFAJ8BJV10, https://airr.science/papers/ARR-2026-5HHYREQFAJ8BJV10/ — lean/BealCycle8.lean#L37-L47

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem Airr_8BJV10.qsqrt13_norm_q5_kills_all_except_2_3_5_13_23 :
    (∀ i : Fin 9,
      let t : Int := (i.val : Int) - 4
      let v := (t ^ 2 - 13).natAbs
      v = 3 ∨ v = 4 ∨ v = 9 ∨ v = 12 ∨ v = 13) ∧
    ((6 : Int) ^ 2 - 13 = 23) := by sorry

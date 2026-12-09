-- Prove2me | Theorems.hex_6d.hex_a5.Thm_IntegralResistanceCore_coprime_two_a_sub_one_two_a
-- name    : IntegralResistanceCore.coprime_two_a_sub_one_two_a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:11:43.695162+00:00
-- url     : https://prove2.me/theorems/6da564eb-5e94-5541-a92b-07e0395f2bdb
-- title:
--   Coprime two a sub one two a: 11. Consecutive odd-even coprimality used in K_{a,a} Core4 reduction:
-- statement:
--   11. Consecutive odd-even coprimality used in K_{a,a} Core4 reduction:
--       gcd(2*a - 1, 2*a) = 1 for all a >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.coprime_two_a_sub_one_two_a` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L186-L194

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.coprime_two_a_sub_one_two_a (a : Nat) (ha : 1 ≤ a) :
    Nat.Coprime (2 * a - 1) (2 * a) := by sorry

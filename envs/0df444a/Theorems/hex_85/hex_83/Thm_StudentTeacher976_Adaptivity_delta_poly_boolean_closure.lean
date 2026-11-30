-- Prove2me | Theorems.hex_85.hex_83.Thm_StudentTeacher976_Adaptivity_delta_poly_boolean_closure
-- name    : StudentTeacher976.Adaptivity.delta_poly_boolean_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:57:48.255779+00:00
-- url     : https://prove2.me/theorems/8583d9ea-caf3-586a-91a6-d044135a43ad
-- title:
--   Deterministic oracle decision classes with polynomial advice are Boolean closed
-- statement:
--   At each hierarchy level, deterministic polynomial-time oracle languages with polynomial advice are closed under Boolean operations. If $L,K\in\Delta_{i+1}^p/\mathrm{poly}$, then
--
--   $$L^{\mathrm c},\quad L\cap K,\quad L\cup K\quad\in\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   Each resulting language has one fixed oracle program, one global polynomial clock and a polynomially bounded advice word depending only on the original input length. The original two languages may use different programs, advice families and fixed oracles in the same hierarchy level. No complement closure of a nondeterministic hierarchy level is asserted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 deterministic oracle conventions, Theorem1.4 p7 polynomial-advice decision class and Section3.1 p21 Algorithm1 combining advice lookup and simulation. Operational Boolean closure of the source decision-advice interface.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.delta_poly_boolean_closure (i : ℕ) (L K : Language) (hL : L∈DeltaPoly i) (hK : K∈DeltaPoly i) :
    Lᶜ∈DeltaPoly i ∧ (L∩K)∈DeltaPoly i ∧ (L∪K)∈DeltaPoly i := by sorry

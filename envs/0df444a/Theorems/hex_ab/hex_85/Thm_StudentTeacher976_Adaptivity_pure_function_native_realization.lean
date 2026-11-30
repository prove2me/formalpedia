-- Prove2me | Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
-- name    : StudentTeacher976.Adaptivity.pure_function_native_realization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:31.393125+00:00
-- url     : https://prove2.me/theorems/ab85b101-7956-57a0-9f2a-17c35ec90de0
-- title:
--   Pure polynomial-time functions have one native realizer for every oracle
-- statement:
--   Let $f:\{0,1\}^*\to\{0,1\}^*$ be a total word function computed in polynomial time by the published pure multitape model. There is one finite transition-table native oracle machine $M$ such that, for every fixed Boolean oracle $O$, a polynomial clock $p$ can be chosen before all inputs with
--
--   $$
--   \forall x,\qquad
--   M^O(x)\text{ halts by }p(|x|)\text{ and its complete output is }f(x).
--   $$
--
--   The native Boolean result is the first bit of $f(x)$, with false used for the empty output. The same machine works for every oracle; no computational assumption on that oracle is imposed. Input and output words use their exact standard bit encodings, including the empty word and malformed structured words.
--
--   This supplies the forward model bridge for ordinary polynomial-time routines in Definition1.2 and for the length computations in AppendixA. In particular, pure polynomial-time word functions can be used in each native oracle-function class after selecting a permitted fixed oracle. The program and its clock are global over inputs.
-- source:
--   Daniel Gottesman, CMSC858L Quantum Complexity, Spring2023, Notes Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p4, Definition3 (ordinary computational capabilities remain in the oracle model). Exact finite-machine bridge for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and the algorithmic size conversion of AppendixA pp39–40.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.pure_function_native_realization (f : Word → Word)
    (hf : ComputableInPolyTime f encBits encBits) :
    ∃ M : OTM, ∀ O : Oracle, ∃ p : Polynomial ℕ, ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by sorry

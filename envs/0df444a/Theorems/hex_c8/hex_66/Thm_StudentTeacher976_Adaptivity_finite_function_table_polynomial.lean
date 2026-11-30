-- Prove2me | Theorems.hex_c8.hex_66.Thm_StudentTeacher976_Adaptivity_finite_function_table_polynomial
-- name    : StudentTeacher976.Adaptivity.finite_function_table_polynomial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:01:03.117485+00:00
-- url     : https://prove2.me/theorems/c866afc5-d9a9-57d6-8584-3379ba5f87ac
-- title:
--   An arbitrary fixed finite function table has a pure polynomial-time realization
-- statement:
--   Fix any function $f$ from binary words to binary words and any fixed finite set $S$ of words. The exact table function
--
--   $$F(x)=\begin{cases}f(x),&x\in S,\\[],&x\notin S\end{cases}$$
--
--   has a pure polynomial-time multitape realization. No computability hypothesis on $f$ is needed: only its finitely many values on $S$ are used. The program and polynomial clock may depend on this fixed table; no uniform polynomial bound in a variable table size is asserted.
--
--   This justifies choosing valid answers on finitely many exceptional small inputs when extending a resource simulation valid at all sufficiently large lengths.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA pp39–40, conversion stated for sufficiently large decision-input sizes, together with Definition1.2 p7 requiring one total uniform student on all inputs. Standard finite-table supporting step for the exceptional small-input cases in eventual resource embedding.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.finite_function_table_polynomial (f : Word → Word) (S : Finset Word) :
    ComputableTidilyInPolyTime (fun x => if x∈S then f x else []) encBits encBits := by sorry

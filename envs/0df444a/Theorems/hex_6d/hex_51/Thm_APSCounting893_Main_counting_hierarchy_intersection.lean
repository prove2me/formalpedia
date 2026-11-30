-- Prove2me | Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
-- name    : APSCounting893.Main.counting_hierarchy_intersection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:32:00.686859+00:00
-- url     : https://prove2.me/theorems/6d517a5c-0365-547d-bf9d-00f3109208ab
-- title:
--   The counting hierarchy is closed under binary intersection
-- statement:
--   Let $A$ and $B$ be total languages of finite binary words. If each language belongs to the counting hierarchy, then
--   $$A\cap B\in\mathrm{CH}.$$
--
--   The two given languages may use different fixed hierarchy levels and different uniform finite oracle machines. The conclusion supplies one fixed level and a total decider for their conjunction. This is the binary-conjunction consequence of the fixed finite oracle-combination principle in Section 3.4, and is used to restrict a coefficient-bit language to the exact encoded validity domain.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, printed p. 15, paragraph “The Counting Hierarchy”: closure under polynomial-time Turing reductions at a fixed level and combination of a fixed finite collection of such oracles. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Binary intersection is the conjunction instance of this stated closure principle.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.counting_hierarchy_intersection (A B : Language)
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x : Word=>A x ∧ B x) := by sorry

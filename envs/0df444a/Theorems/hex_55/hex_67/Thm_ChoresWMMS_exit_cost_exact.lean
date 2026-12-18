-- Prove2me | Theorems.hex_55.hex_67.Thm_ChoresWMMS_exit_cost_exact
-- name    : ChoresWMMS.exit_cost_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:50:20.165053+00:00
-- url     : https://prove2.me/theorems/556751a9-ec44-5aba-b687-7379a556cb2f
-- title:
--   Algorithm 1: an exiting agent's cost is exactly $3\,\mathrm{WMMS}_i$, and she gets nothing afterwards
-- statement:
--   This is the statement accompanying Algorithm 1 (Section 2.2, p. 7, and Section 4, p. 9): "An agent $a_i$ exits the algorithm (and becomes inactive) if her value for her allocated items is no smaller than $3\,\mathrm{WMMS}_i$. Due to the properties of canonical instances, this value is exactly $3\,\mathrm{WMMS}_i$ but cannot exceed it."
--
--   Let $I$ be a canonical instance, so $\mathrm{WMMS}_i=w_i$, and consider any run of Algorithm 1 with any tie-breaking. Let $a$ be an agent whose cost reaches $3w_a$ at some round, and let $f_a$ be the first round $h$ at which $v_a(A^h_a)\ge 3w_a$. Then:
--
--   1. $f_a\le m$;
--   2. at the moment she exits, her cost is exactly
--   $$v_a(A^{f_a}_a)=3w_a=3\,\mathrm{WMMS}_a ;$$
--   3. she becomes inactive: she receives no further item, i.e. $A^h_a=A^{f_a}_a$ for every $h\ge f_a$.
--
--   **Formalization Note.** The proof uses Claim 2 (`ChoresWMMS.claim_2`, already proved on the platform), which says the final cost of every agent is at most $3w_a$. $A^h_a$ is `bundleAfter own h a` and $f_a$ is `exitRound I own a`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.2, p. 7: 'An agent a_i exits the algorithm (and becomes inactive) if her value for her allocated items is no smaller than 3WMMS_i. Due to the properties of canonical instances, this value is exactly 3WMMS_i but cannot exceed it'; Algorithm 1 lines 6-7 (p. 9)

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem exit_cost_exact {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (a : Fin n)
    (hex : ∃ h ≤ m, 3 * I.w a ≤ I.cost a (bundleAfter own h a)) :
    exitRound I own a ≤ m ∧
    I.cost a (bundleAfter own (exitRound I own a) a) = 3 * I.w a ∧
    ∀ h, exitRound I own a ≤ h → bundleAfter own h a = bundleAfter own (exitRound I own a) a := by sorry

end ChoresWMMS

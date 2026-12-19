-- Prove2me | Theorems.hex_ae.hex_05.Thm_ChoresWMMS_canonical_form_transfer
-- name    : ChoresWMMS.canonical_form_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:55.278397+00:00
-- url     : https://prove2.me/theorems/ae054fbf-d404-5e6a-ae44-e1d3f3db5438
-- title:
--   Lower-bound instances can be normalized and sorted
-- statement:
--   Every WMMS lower-bound instance can be put into the standard form used in the mission paper's statements.
--
--   Let $I=(N,M,w,v)$ be a valid chore instance (positive weights, nonnegative costs) on finite sets of agents $N\neq\emptyset$ and items $M$, and let $\rho\in\mathbb R$. Suppose no allocation of $I$ is better than $\rho$-WMMS, that is, no allocation is $\beta$-WMMS for any $\beta<\rho$. Then there are $n\ge1$, $m$, and a valid instance $I'$ with agents $\{1,\dots,n\}$ and items $\{1,\dots,m\}$ such that:
--
--   1. the weights are normalized: $w'_1+\dots+w'_n=1$;
--   2. the weights are in decreasing order: $w'_1\ge w'_2\ge\dots\ge w'_n$;
--   3. no allocation of $I'$ is better than $\rho$-WMMS.
--
--   Concretely, $I'$ is obtained by sorting the agents by decreasing weight, enumerating the items, and dividing every weight by the total weight. This lets a lower bound proved on a convenient instance, such as the family $I_{t,K}$, be stated in exactly the form of Theorem 4 of the mission paper.
-- source:
--   Li, Wang, Xing, 'Constant Weighted Maximin Share Approximations for Chores', arXiv:2510.06581v2, Section 2, p. 5 (WLOG normalized weights w_1 >= ... >= w_n summing to 1), and the form of Theorem 4, p. 15.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem canonical_form_transfer {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (ρ : ℝ)
    (h : NoAllocationBetterThan I ρ) :
    ∃ (n m : ℕ) (_ : NeZero n) (I' : Instance (Fin n) (Fin m)),
      I'.Valid ∧ I'.Normalized ∧ Antitone I'.w ∧ NoAllocationBetterThan I' ρ := by sorry

end ChoresWMMS

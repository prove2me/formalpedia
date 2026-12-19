-- Prove2me | Theorems.hex_5d.hex_39.Thm_ChoresWMMS_scaled_packing_wmms_bound
-- name    : ChoresWMMS.scaled_packing_wmms_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:06:56.211937+00:00
-- url     : https://prove2.me/theorems/5d39715e-ec16-54fd-9709-ac83e09943db
-- title:
--   Scaled packing $a\,v_i(A_j)\le w_j$ implies $\mu_i\le w_i/a$ (Lemma 5.5)
-- statement:
--   A scaled packing certificate bounds the WMMS (Lemma 5.5).
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative additive costs, let $i$ be an agent and $a>0$. Suppose some allocation $A=(A_j)_{j\in N}$ packs agent $i$'s costs, scaled by $a$, within the weights:
--   $$
--   a\,v_i(A_j)\le w_j\qquad\text{for every }j\in N .
--   $$
--   Then
--   $$
--   \mu_i=\mathrm{WMMS}_i\le\frac{w_i}{a}.
--   $$
--
--   This is how Lemma 5.5 turns explicit whole-item packings into upper bounds on the benchmarks. With $a_i=qW_i$ it gives $\mu_i\le w_i/a_i=1/(qn_i)$ for $i\ge2$, and with scale $q$ it gives $\mu_1\le t/q$ for the root. The construction of the packings themselves is the content of Lemmas 5.3 and 5.4.
--
--   **Formalization Note** $\mathrm{WMMS}_i=w_i\min_A\max_j v_i(A_j)/w_j$, with allocations represented as maps from items to agents.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 5.5, p. 13: 'Thus a_i v_i packs inside the weights, and µ_i ≤ w_i/a_i = 1/(q n_i). ... This packs q v_1 within the weights and gives µ_1 ≤ t/q.' WMMS as in Definition 3.1, eq. (1), p. 3.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem scaled_packing_wmms_bound {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (a : ℝ) (ha : 0 < a) (A : M → N)
    (hA : ∀ j, a * I.cost i (bundle A j) ≤ I.w j) :
    WMMS I i ≤ I.w i / a := by sorry

end ChoresWMMS

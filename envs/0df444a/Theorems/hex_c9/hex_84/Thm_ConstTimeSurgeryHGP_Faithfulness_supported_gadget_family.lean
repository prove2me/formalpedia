-- Prove2me | Theorems.hex_c9.hex_84.Thm_ConstTimeSurgeryHGP_Faithfulness_supported_gadget_family
-- name    : ConstTimeSurgeryHGP.Faithfulness.supported_gadget_family
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-14T22:13:00.433221+00:00
-- url     : https://prove2.me/theorems/c984126f-258c-5730-bb56-9d5ea737d457
-- title:
--   Theorem 1, supported gadget family (corrected construction and space bound)
-- statement:
--   For every natural sparsity bound $\Delta$ there are natural constants $w$ and $K$, chosen before all codes and measured operators, with the following property. Let $C_\bullet,D_\bullet$ be two-term based complexes, suppose $\partial_C$ is $\Delta$-sparse, let $c_1,\dots,c_t\in\ker\partial_{C,1}$ be linearly independent, and assume for every $i$ that either every degree-zero check of $C$ meets $\operatorname{supp}(c_i)$ in at most two degree-one cells, or $D_1$ has no basis cell. For every $d\le d_1(C\otimes D),d^1(C\otimes D)$ there exist complexes $G[i]_\bullet$ and chain maps $g[i]:G[i]_\bullet\to C_\bullet$ such that, writing
--
--   $$s_K(x)=Kx(\lfloor\log_2x\rfloor+1)^3,$$
--
--   1. every $g[i]$ satisfies gadget conditions 1--4 with sparsity $w$;
--   2. $\dim G[i]_1+\dim G[i]_0+\dim G[i]_{-1}\le s_K(|c_i|)$;
--   3. every row of $g[i]_0$ has weight at most one, or $D_1=0$;
--   4. the lifted maps $g[i]\otimes\mathrm{id}_D$ satisfy fast surgery conditions 1, 2, and 3 at distance $d$; and
--   5. each lifted ancilla satisfies
--      $$\dim(G[i]\otimes D)_0\le s_K(|c_i|)\max(\dim D_0,\dim D_1),$$
--      and if $\dim D_0\le2\dim D_1$, then
--      $$\dim(G[i]\otimes D)_0\le s_K(|c_i|)\,2\dim D_1.$$
--
--   Differences from the source:
--   - correction: Theorem 1 and Proposition 6 claim the construction for arbitrary measured cycles → Lean requires, for each $c_i$, that every check meets its support in at most two bits, or that $D_1=0$; reason: a check meeting the support in four or more bits forces at least two incident gadget edges and triggers the condition-3 counterexample
--   - encoding: Lemma 1 states constant sparsity and $O(|c_i|\log^3|c_i|)$ gadget size → Lean states $\forall\Delta\,\exists w,K$ before $C,D,t,c,d$ and uses $s_K(x)=Kx(\operatorname{Nat.log}_2x+1)^3$; reason: this pins the uniform constants and the $+1$ handles the boundary values $x=0,1$
--   - correction: equation (69) gives $2\dim D_1$ unconditionally → Lean gives the always-valid factor $\max(\dim D_0,\dim D_1)$ and recovers $2\dim D_1$ when $\dim D_0\le2\dim D_1$; reason: equation (68) grows with $\dim D_0$, so the printed bound fails when $\dim D_0/\dim D_1$ is unbounded
--   - generalization: $d$ is the distance parameter of the $[[n,k,d]]$ HGP code → Lean proves the construction for every natural $d$ below both $d_1(C\otimes D)$ and $d^1(C\otimes D)$; reason: the source code distance is one such lower bound
-- source:
--   arXiv:2603.02157v1, Section III A and Theorem 1, pp. 10, 13-14

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP.Faithfulness

open BasedComplex

/-- The supported form of the Section III A construction (arXiv:2603.02157v1, pp. 10,
13--14).  For every sparsity bound `Δ`, the gadget sparsity `w` and the constant `K` in
`K x (log₂ x + 1)³` are chosen uniformly before the factor complexes, measured cycles,
number of surgeries, and distance.

The support premise says, separately for every measured cycle, that each degree-zero check of
`C` meets its support in at most two degree-one cells, or that `D₁` is empty.  The conclusion
includes the row condition needed by the corrected Theorem 1, all three fast-surgery
conditions, the uniform gadget-size bound, and both the corrected `max(dim D₀, dim D₁)`
space bound and the printed `2 dim D₁` specialization under its necessary dimension
comparison. -/
theorem supported_gadget_family :
    ∀ Δ : ℕ, ∃ w K : ℕ, ∀ (C D : BasedComplex),
      IsTwoTerm C → IsTwoTerm D → BlockSparse C.bd 0 1 Δ →
      ∀ (t : ℕ) (c : Fin t → C.Cell → ZMod 2),
        (∀ i, C.IsCycle 1 (c i)) →
        LinearIndependent (ZMod 2) c →
        (∀ i,
          (∀ q, C.deg q = 0 →
            (Finset.univ.filter fun b =>
              C.deg b = 1 ∧ C.bd q b ≠ 0 ∧ c i b ≠ 0).card ≤ 2) ∨
          (∀ y : D.Cell, D.deg y ≠ 1)) →
        ∀ d : ℕ,
          (d : ℕ∞) ≤ (tensor C D).sysDist 1 →
          (d : ℕ∞) ≤ (tensor C D).cosysDist 1 →
          ∃ (G : Fin t → BasedComplex) (g : ∀ i, ChainMap (G i) C),
            (∀ i, IsMeasurementGadget (g i) (c i) w) ∧
            (∀ i, GadgetCond5 (G i) (c i)
              (fun x => K * x * (Nat.log 2 x + 1) ^ 3)) ∧
            (∀ i,
              (∀ q, C.deg q = 0 →
                (Finset.univ.filter fun e =>
                  (G i).deg e = 0 ∧ (g i).mat q e ≠ 0).card ≤ 1) ∨
              (∀ y : D.Cell, D.deg y ≠ 1)) ∧
            FastSurgeryCond1 (fun i => (g i).tensorId D) d ∧
            (∀ i, FastSurgeryCond2 (tensor (G i) D) d) ∧
            (∀ i, FastSurgeryCond3 ((g i).tensorId D)) ∧
            (∀ i,
              (tensor (G i) D).dimAt 0 ≤
                  (K * wt (c i) * (Nat.log 2 (wt (c i)) + 1) ^ 3) *
                    max (D.dimAt 0) (D.dimAt 1) ∧
              (D.dimAt 0 ≤ 2 * D.dimAt 1 →
                (tensor (G i) D).dimAt 0 ≤
                  (K * wt (c i) * (Nat.log 2 (wt (c i)) + 1) ^ 3) *
                    (2 * D.dimAt 1))) := by sorry

end ConstTimeSurgeryHGP.Faithfulness

-- Prove2me | Theorems.hex_56.hex_99.Thm_ConstTimeSurgeryHGP_proposition_6
-- name    : ConstTimeSurgeryHGP.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:23.406428+00:00
-- url     : https://prove2.me/theorems/56993680-bf14-57af-afd9-99c4235dbdca
-- title:
--   Proposition 6: meta-check distance and disjointness of $A[i]_\bullet=(G[i]\otimes D)_\bullet$ (corrected: Lemma 2; condition 3 needs rows of $g[i]_0$ of weight $\le1$ or $D_1=0$)
-- statement:
--   In the setting of Proposition 5 (two-term $C_\bullet$, $D_\bullet$; linearly independent $c_1,\dots,c_t\in\ker\partial_C$; gadgets $g[i]:G[i]_\bullet\to C_\bullet$ with gadget conditions 1-4; $A[i]_\bullet=(G[i]\otimes D)_\bullet$, $f[i]=g[i]\otimes\mathrm{id}_D$), let $d$ be a natural number with $d\le d_1((C\otimes D)_\bullet)$ and $d\le d^1((C\otimes D)_\bullet)$. Then for every $i$:
--
--   1. (fast surgery condition 2) the meta-check distance satisfies
--   $$
--   d^1(A[i]_\bullet)\ge d ;
--   $$
--   2. (fast surgery condition 3) if every row of $g[i]_0:G[i]_0\to C_0$ has weight at most $1$, or $D_1=0$, then for distinct standard basis vectors $u\neq v$ of $A[i]_1=(G[i]_1\otimes D_0)\oplus(G[i]_0\otimes D_1)$ the vectors $f[i]_1(u)$ and $f[i]_1(v)$ have disjoint supports.
--
--   Condition 2 protects each surgery against measurement errors; condition 3 controls error propagation in the fast surgery protocol.
--
--   **Formalization Note** The meta-check distance is the $1$-cosystolic distance of the unshifted complex $A[i]_\bullet$ (meta-checks $G[i]_1\otimes D_1$ in degree 2 over $Z$-checks in degree 1).
--
--   Differences from the source:
--   - correction: "conditions 2 and 3 of Lemma 1" → fast surgery conditions 2 and 3 of Lemma 2; reason: typo; the proof establishes $d^1(A[i]_\bullet)\ge d$ and the disjointness of $f[i]_1$, which are Lemma 2's conditions 2 and 3.
--   - correction: condition 3 unconditionally → condition 3 under the added premise that every row of $g[i]_0$ has weight at most $1$ or $D_1=0$; reason: the proof only invokes the $1$-sparsity of $g[i]_1$, which does not control the block $g[i]_0\otimes\mathrm{id}_{D_1}$ of $f[i]_1$; the claim is false without the premise (DISPROOF.md: a $K_4$ gadget satisfying conditions 1-4 for a weight-4 check, $D_1\ne0$); excluded cases: exactly the failing ones, $D_1\ne0$ and some check of $C_0$ hit by two edges of $G[i]_0$ (forced whenever a check meets $\operatorname{supp}c_i$ in at least $4$ bits).
--   - generalization: $d$ is the code distance → any natural $d$ at most both distances; reason: the code distance $\min(d_1,d^1)$ is such a $d$.
--   - generalization: gadgets from Lemma 1 (conditions 1-5) → conditions 1-4; reason: condition 5 plays no role.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 6, p. 13 (proof eqs. (66)-(67)); Lemma 2 conditions 2-3, p. 8

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 6 (arXiv:2603.02157v1, p. 13; corrected): each ancilla complex
`A[i]• = (G[i] ⊗ D)•` has meta-check distance `d^1(A[i]•) ≥ d` (fast surgery condition 2), and,
when every row of `g[i]_0` has weight at most 1 or `D_1 = 0`, `f[i] = g[i] ⊗ id_D` maps
distinct basis vectors of `A[i]_1` to vectors with disjoint supports (fast surgery condition 3). -/
theorem proposition_6 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1)
    (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    (∀ i, FastSurgeryCond2 (tensor (G i) D) d) ∧
      (∀ i, (∀ q, C.deg q = 0 →
          (Finset.univ.filter fun e => (G i).deg e = 0 ∧ (g i).mat q e ≠ 0).card ≤ 1) ∨
          (∀ y : D.Cell, D.deg y ≠ 1) →
        FastSurgeryCond3 ((g i).tensorId D)) := by sorry

end ConstTimeSurgeryHGP

-- Prove2me | Theorems.hex_ad.hex_b5.Thm_WeldedTreeLB_lemma_A_3
-- name    : WeldedTreeLB.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:40.396672+00:00
-- url     : https://prove2.me/theorems/adb5b3bc-90a5-5c11-9729-540823b4dbe3
-- title:
--   Lemma A.3 — restriction to an event: ‖1_B F_{i,*}‖² ≤ ℓp
-- statement:
--   In a sector arising from a color-word state: let $F_{i,*}$ be the restriction of $F_i$ to a collection of allowed anchors $X_{i,a}=v$ involving $\ell$ distinct core vertices (each summand restricted to the span of the selected indicators $b_{i,a,v}$). If $\Pr_{\mu_i}[B\mid X_{i,a}=v]\le p$ for every anchor of the collection, then $\|1_BF_{i,*}\|^2\le\ell p$ (106). The same bound holds for $F_i\otimes F_j$ (distinct cores) restricted to a collection of pairs of anchors, $p$ bounding the conditional probability given both anchors and $\ell$ the number of distinct pairs of core vertices.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - reading: "the restriction of F_i to a collection of allowed anchors" (p. 33) → the bound for every family α with α a in the span of the selected b_{i,a,v} (pairs: products b_{i,a,v} ⊗ b_{j,b,w}); reason: the definition of the restriction on p. 33
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.3, p. 33

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.3** (Restriction to an event; arXiv:2609.26712v1, Lemma A.3, p. 33, eq. (106)). Let
`F_{i,*}` be the restriction of `F_i` to a collection of allowed anchors `X_{i,a} = v` involving `ℓ`
distinct core vertices (each summand restricted to the span of the selected indicators `b_{i,a,v}`).
If `Pr_{μ_i}[B | X_{i,a} = v] ≤ p` for every anchor of the collection, then `‖1_B F_{i,*}‖² ≤ ℓ p`.
The same holds for `F_i ⊗ F_j` (distinct cores) restricted to a collection of pairs of anchors, with
`p` bounding the conditional probability given both anchors and `ℓ` counting the distinct pairs of
core vertices. -/
theorem lemma_A_3 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) :
    (∀ (i : Fin σ.q) (coll : Finset (Fin (σ.core i).m × Om n)) (B : PlC σ i → Prop) (p : ℝ),
      (∀ av ∈ coll, AllowedAnchor σ i av.1 av.2) →
      (∀ av ∈ coll, condProbC σ i B av.1 av.2 ≤ p) →
      ∀ α : Fin (σ.core i).m → Hil (PlC σ i),
        (∀ a, α a ∈ Submodule.span ℂ {w | ∃ v, (a, v) ∈ coll ∧ w = bInd σ i a v}) →
        ‖(by classical exact diagProj B : Op (PlC σ i)) (Fsum σ i α)‖ ^ 2 ≤
          ((coll.image Prod.fst).card : ℝ) * p * dsNormSq σ i α) ∧
    (∀ (i j : Fin σ.q), i ≠ j →
      ∀ (coll : Finset ((Fin (σ.core i).m × Om n) × (Fin (σ.core j).m × Om n)))
        (B : PlC σ i × PlC σ j → Prop) (p : ℝ),
      (∀ x ∈ coll, AllowedAnchor σ i x.1.1 x.1.2 ∧ AllowedAnchor σ j x.2.1 x.2.2) →
      (∀ x ∈ coll, condProb2 σ i j B x.1.1 x.1.2 x.2.1 x.2.2 ≤ p) →
      ∀ α : Fin (σ.core i).m × Fin (σ.core j).m → Hil (PlC σ i × PlC σ j),
        (∀ ab, α ab ∈ Submodule.span ℂ {w | ∃ v vb, ((ab.1, v), (ab.2, vb)) ∈ coll ∧
          w = WithLp.toLp 2 fun φ : PlC σ i × PlC σ j => bInd σ i ab.1 v φ.1 * bInd σ j ab.2 vb φ.2}) →
        ‖(by classical exact diagProj B : Op (PlC σ i × PlC σ j)) (∑ ab, α ab)‖ ^ 2 ≤
          ((coll.image fun x => (x.1.1, x.2.1)).card : ℝ) * p * ∑ ab, ‖α ab‖ ^ 2) := by sorry

end WeldedTreeLB

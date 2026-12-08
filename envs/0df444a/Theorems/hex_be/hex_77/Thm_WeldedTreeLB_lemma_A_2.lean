-- Prove2me | Theorems.hex_be.hex_77.Thm_WeldedTreeLB_lemma_A_2
-- name    : WeldedTreeLB.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:47.750997+00:00
-- url     : https://prove2.me/theorems/be777921-fbb8-55ee-b3aa-1d5e46ffad04
-- title:
--   Lemma A.2 — orthogonal anchor decomposition; F_i has an isometric right inverse
-- statement:
--   In a sector arising from a color-word state, for each core $i$ there are mutually orthogonal subspaces $V_{i,a}\subseteq L^2(X_{i,a})$, $a\in I_i$, with $K_i=\bigoplus_aV_{i,a}$ (100). Consequently $F_i$ has an isometric (linear) right inverse on $K_i$; in particular every $f\in K_i$ has $\alpha$ with $F_i\alpha=f$, $\|\alpha\|\le\|f\|$ (101). For two distinct cores, $F_i\otimes F_j$ has an isometric right inverse on $K_i\otimes K_j$.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: F_i on the external direct sum ⊕_{a∈I_i} L²(X_{i,a}) (99) → families α with α a ∈ L²(X_{i,a}) for anchors a and α a = 0 otherwise, Fsum α = Σ_a α a, norm² Σ_a ‖α a‖²; reason: literal
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.2, p. 32

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.2** (Decomposition by core anchors; arXiv:2609.26712v1, Lemma A.2, p. 32, eqs. (100),
(101)). In a sector arising from a color-word state, for each core `i` there are mutually orthogonal
subspaces `V_{i,a} ⊆ L²(X_{i,a})`, `a ∈ I_i`, with `K_i = ⨁_a V_{i,a}`; consequently `F_i` has an
isometric right inverse, so every `f ∈ K_i` has a preimage `F_i α = f` with `‖α‖ ≤ ‖f‖`; and for two
distinct cores `F_i ⊗ F_j` has an isometric right inverse on `K_i ⊗ K_j`. -/
theorem lemma_A_2 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) :
    (∀ i : Fin σ.q,
      (∃ V : Fin (σ.core i).m → Submodule ℂ (Hil (PlC σ i)),
        (∀ a, V a ≤ L2X σ i a) ∧ (∀ a, ¬ (σ.core i).Anchor a → V a = ⊥) ∧
        (∀ a b, a ≠ b → ∀ x ∈ V a, ∀ y ∈ V b, inner ℂ x y = 0) ∧
        Ki σ i = ⨆ a, V a) ∧
      (∃ Rinv : Hil (PlC σ i) →ₗ[ℂ] (Fin (σ.core i).m → Hil (PlC σ i)),
        ∀ f ∈ Ki σ i, IsDirectSumElt σ i (Rinv f) ∧ Fsum σ i (Rinv f) = f ∧
          dsNormSq σ i (Rinv f) = ‖f‖ ^ 2) ∧
      (∀ f ∈ Ki σ i, ∃ α, IsDirectSumElt σ i α ∧ Fsum σ i α = f ∧ dsNormSq σ i α ≤ ‖f‖ ^ 2)) ∧
    (∀ i j : Fin σ.q, i ≠ j →
      ∃ Rinv : Hil (PlC σ i × PlC σ j) →ₗ[ℂ]
          (Fin (σ.core i).m × Fin (σ.core j).m → Hil (PlC σ i × PlC σ j)),
        ∀ g ∈ tens2 σ i j (Ki σ i) (Ki σ j),
          (∀ ab, ((σ.core i).Anchor ab.1 ∧ (σ.core j).Anchor ab.2 ∧
              Rinv g ab ∈ tens2 σ i j (L2X σ i ab.1) (L2X σ j ab.2)) ∨ Rinv g ab = 0) ∧
          ∑ ab, Rinv g ab = g ∧ ∑ ab, ‖Rinv g ab‖ ^ 2 = ‖g‖ ^ 2) := by sorry

end WeldedTreeLB

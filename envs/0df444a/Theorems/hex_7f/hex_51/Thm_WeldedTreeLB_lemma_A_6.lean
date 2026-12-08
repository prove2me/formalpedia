-- Prove2me | Theorems.hex_7f.hex_51.Thm_WeldedTreeLB_lemma_A_6
-- name    : WeldedTreeLB.lemma_A_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:43.266731+00:00
-- url     : https://prove2.me/theorems/7f51a0cd-4335-5ed5-8799-5ff25bccfcce
-- title:
--   Lemma A.6 — pairwise collision estimate (122)
-- statement:
--   In a sector arising from a color-word state, under (115), for cores $i<j$: $\|1_{J_{ij}}g\|^2\le(8t_i^2t_j^2/\sqrt N)\|g\|^2$ for every $g\in(K_i\otimes K_j)\cap B_{ij}^\perp$ (122), and $\|1_{I_i}\Pi_{K_i}\|^2\le8t_i^3/\sqrt N$.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: assumption (115): t ≥ 1, Σ_i t_i ≤ t, τ = t²/N^{1/4} ≤ 1/64 (p. 35) → Assume115 σ t; reason: literal
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.6, p. 37

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.6** (Pairwise collision estimate; arXiv:2609.26712v1, Lemma A.6, p. 37, eq. (122)).
In a sector arising from a color-word state, under (115), for cores `i < j`:
`‖1_{J_ij} g‖² ≤ (8t_i²t_j²/√N)‖g‖²` for every `g ∈ (K_i ⊗ K_j) ∩ B_ij^⊥`, and
`‖1_{I_i} Π_{K_i}‖² ≤ 8t_i³/√N`. -/
theorem lemma_A_6 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) (t : ℕ)
    (ht : Assume115 σ t) (i j : Fin σ.q) (hij : i < j) :
    (∀ g ∈ tens2 σ i j (Ki σ i) (Ki σ j) ⊓ (Bij σ i j)ᗮ,
      ‖(by classical exact diagProj (EvJ σ i j) : Op (PlC σ i × PlC σ j)) g‖ ^ 2 ≤
        8 * ((σ.core i).m : ℝ) ^ 2 * ((σ.core j).m : ℝ) ^ 2 / Real.sqrt ((2 : ℝ) ^ n) * ‖g‖ ^ 2) ∧
    ‖(by classical exact diagProj (EvI σ i) : Op (PlC σ i)) * (Ki σ i).starProjection‖ ^ 2 ≤
      8 * ((σ.core i).m : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ n) := by sorry

end WeldedTreeLB

-- Prove2me | Theorems.hex_7d.hex_f9.Thm_WeldedTreeLB_lemma_A_9
-- name    : WeldedTreeLB.lemma_A_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:47.911736+00:00
-- url     : https://prove2.me/theorems/7df9df1a-a8fb-5052-a89a-e9cf791a245d
-- title:
--   Lemma A.9 — overflow estimate and the clipped span for overflow through a block root
-- statement:
--   In a sector arising from a color-word state, under (115), let $x$ mark the vertex $r$ of core $C_j$ and let $E$ be the overflow event ($X_{j,r}$ is a block root and $c$ is the color of its parent edge). If $C_j$ is free, with $J=U\otimes\bigotimes_{k\ne j}K_k$, $U=L^2(X_{j,r})$ (139)-(140): $EJ\subseteq J$ and $\|Eg\|^2\le(8t_j/\sqrt N)\|g\|^2$ for $g\in K\cap J^\perp$ (141). If $C_j$ is forced ($J=\{0\}$): $\|Eg\|^2\le(8/\sqrt N)\|g\|^2$ for all $g\in K$ (142). In both cases $H^{x,c}=MJ+(I-E)MK$ (143).
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - reading: "a placement is good if distinct ordinary components … occupy distinct blocks", with ordinary and weld edges defined "for a placement of positive µ-probability" (p. 33) → Good σ φ requires 0 < μ(φ) and that distinct ordinary components occupy distinct blocks; reason: the source defines ordinary components only for positive-probability placements; on vectors √μ·f the null placements carry no weight
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: "M_σ f = h", identifying functions on good placements with Σ_ϕ √μ(ϕ) f(ϕ)|D_ϕ⟩ (113) → iota σ (Mop σ f) = h; reason: the identification (113) made explicit
--   - encoding: assumption (115): t ≥ 1, Σ_i t_i ≤ t, τ = t²/N^{1/4} ≤ 1/64 (p. 35) → Assume115 σ t; reason: literal
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.9, p. 40

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.9** (Overflow estimate; arXiv:2609.26712v1, Lemma A.9, pp. 40–41, eqs. (139)–(143)).
In a sector arising from a color-word state, under (115), let the label `x` mark the vertex `r` of
core `C_j` and let `E` be the overflow event (`X_{j,r}` is a block root and `c` is the color of its
parent edge). If `C_j` is free, with `J = U ⊗ ⨂_{k≠j} K_k`, `U = L²(X_{j,r})`: `EJ ⊆ J` and
`‖Eg‖² ≤ (8t_j/√N)‖g‖²` for `g ∈ K ∩ J^⊥`. If `C_j` is forced (`J = {0}`):
`‖Eg‖² ≤ (8/√N)‖g‖²` for `g ∈ K`. In both cases the clipped color-word span of the sector is
`H^{x,c} = MJ + (I − E)MK`. -/
theorem lemma_A_9 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) (t : ℕ)
    (ht : Assume115 σ t) (x : Lbl n) (c : Color) (j : Fin σ.q) (r : Fin (σ.core j).m)
    (hx : (σ.core j).mark r = some x) :
    ((σ.core j).Free →
      (Jover σ j r).map (EoverOp σ j r c : Hil (Pl σ) →ₗ[ℂ] Hil (Pl σ)) ≤ Jover σ j r ∧
      (∀ g ∈ Ksec σ ⊓ (Jover σ j r)ᗮ,
        ‖EoverOp σ j r c g‖ ^ 2 ≤ 8 * ((σ.core j).m : ℝ) / Real.sqrt ((2 : ℝ) ^ n) * ‖g‖ ^ 2) ∧
      (HsecClip σ x c : Set (Hil (WDb n))) = clipForm σ (Jover σ j r) (Ksec σ) (EoverOp σ j r c)) ∧
    (¬ (σ.core j).Free →
      (∀ g ∈ Ksec σ, ‖EoverOp σ j r c g‖ ^ 2 ≤ 8 / Real.sqrt ((2 : ℝ) ^ n) * ‖g‖ ^ 2) ∧
      (HsecClip σ x c : Set (Hil (WDb n))) = clipForm σ ⊥ (Ksec σ) (EoverOp σ j r c)) := by sorry

end WeldedTreeLB

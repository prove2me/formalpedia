-- Prove2me | Theorems.hex_64.hex_8f.Thm_WeldedTreeLB_lemma_A_8
-- name    : WeldedTreeLB.lemma_A_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:44.722998+00:00
-- url     : https://prove2.me/theorems/648f6a2b-797b-5556-8e16-2f5621cbd041
-- title:
--   Lemma A.8 — entry estimate and the clipped span for entering a block
-- statement:
--   In a sector arising from a color-word state, under (115), let the query $(x,c)$ enter a block $B_u$ from above ($x$ labels a fixed vertex $u_0$ of depth $n/2-1$ and $c$ leads to the root of $B_u$). With $J=\sum_iJ_{i,u}\otimes\bigotimes_{k\ne i}K_k$ (134): $E_uJ=J$; $\|E_ug\|^2\le(8t^2/\sqrt N)\|g\|^2$ for $g\in K\cap J^\perp$ (135); and the clipped color-word span of the sector is $H^{x,c}=MJ+(I-E_u)MK$ (136).
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - reading: "a placement is good if distinct ordinary components … occupy distinct blocks", with ordinary and weld edges defined "for a placement of positive µ-probability" (p. 33) → Good σ φ requires 0 < μ(φ) and that distinct ordinary components occupy distinct blocks; reason: the source defines ordinary components only for positive-probability placements; on vectors √μ·f the null placements carry no weight
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: "M_σ f = h", identifying functions on good placements with Σ_ϕ √μ(ϕ) f(ϕ)|D_ϕ⟩ (113) → iota σ (Mop σ f) = h; reason: the identification (113) made explicit
--   - encoding: assumption (115): t ≥ 1, Σ_i t_i ≤ t, τ = t²/N^{1/4} ≤ 1/64 (p. 35) → Assume115 σ t; reason: literal
--   - reading: "Entering a block from above. The label x is at a fixed vertex of depth n/2 − 1, and color c leads to the root of a fixed block B_u" (p. 39) → hypotheses σ.top u₀ = x, depth u₀ + 1 = n/2, treeNbr u₀ c = ρ, blockOf ρ = B_u; reason: literal
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.8, p. 40

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.8** (Entry estimate; arXiv:2609.26712v1, Lemma A.8, p. 40, eqs. (134)–(136)). In a
sector arising from a color-word state, under (115), let the query `(x, c)` enter a block `B_u` from
above: `x` labels a fixed vertex `u₀` of depth `n/2 − 1` and color `c` leads to the root of `B_u`.
With `J = ∑_i J_{i,u} ⊗ ⨂_{k≠i} K_k`: `E_u J = J`, `‖E_u g‖² ≤ (8t²/√N)‖g‖²` for every
`g ∈ K ∩ J^⊥`, and the clipped color-word span of the sector is `H^{x,c} = MJ + (I − E_u)MK`. -/
theorem lemma_A_8 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) (t : ℕ)
    (ht : Assume115 σ t) (x : Lbl n) (c : Color) (u₀ ρ : Vert n) (β : Bool × ℕ)
    (hx : σ.top u₀ = some x) (hdepth : u₀.depth + 1 = n / 2) (hc : treeNbr u₀ c = some ρ)
    (hβ : blockOf ρ = some β) :
    (Jentry σ β).map (EentryOp σ β : Hil (Pl σ) →ₗ[ℂ] Hil (Pl σ)) = Jentry σ β ∧
    (∀ g ∈ Ksec σ ⊓ (Jentry σ β)ᗮ,
      ‖EentryOp σ β g‖ ^ 2 ≤ 8 * (t : ℝ) ^ 2 / Real.sqrt ((2 : ℝ) ^ n) * ‖g‖ ^ 2) ∧
    (HsecClip σ x c : Set (Hil (WDb n))) = clipForm σ (Jentry σ β) (Ksec σ) (EentryOp σ β) := by sorry

end WeldedTreeLB

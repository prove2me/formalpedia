-- Prove2me | Theorems.hex_68.hex_0f.Thm_CoupledMinMaxHardness_theorem_B_4
-- name    : CoupledMinMaxHardness.theorem_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:58.460412+00:00
-- url     : https://prove2.me/theorems/680f070d-28f2-508e-a9d7-6f5af3380f0c
-- title:
--   Theorem B.4 (corrected: b : [0,1]^d → ℝ^n in QuasiVI) — QuasiVI and GDAFixedPoint-Indep are in PPAD
-- statement:
--   The encoded promise search problems **QuasiVI** (Problem 8: $G,L,\epsilon>0$, $\nu>0$, a $G$-Lipschitz operator circuit $F$, $L$-Lipschitz circuits $A$ and $b$ defining $Q^\nu(\tilde z)=\{z\in[0,1]^d:A(\tilde z)z\le b(\tilde z)+\nu\mathbf 1\}$, $Q(z)\neq\emptyset$ on the cube; answers: rational $z\in Q^\nu(z)$ with $F(z)^\top(\tilde z-z)\ge-\epsilon$ for all $\tilde z\in Q^\nu(z)$) and **GDAFixedPoint-Indep** (Problem 7) are in PPAD: each is total on its promise and reduces to End-of-the-Line by a polynomial-time search reduction.
--
--   Differences from the source:
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
--   - reading: algebraic circuits: a directed acyclic graph with gates {+, ∗, max, ×c}, also described with out-degree one and as a tree (p. 24) → straight-line circuits whose gates may be reused, with gates +, ∗, max, ×c and rational constant leaves, well-behaved (at most log₂ size(C) multiplications on any path to an output); reason: the paper adopts the model of Fearnley et al. (footnote 11), whose circuits are DAGs with constants; the affine gradients Dx + c of the paper's own reductions (p. 46) need constants
--   - encoding: or output ⊥ if no such point exists → the code of ⊥ is an answer exactly when no real point satisfies the conditions; every other answer is the code of a rational point; reason: answers of a Turing-model search problem are finite strings
--   - encoding: in PPAD → membership in the published QuasiStrictNE.PPAD: totality on the promise and a CardinalMatching.SearchReduces reduction to End-of-the-Line; reason: the definition of PPAD on p. 24
-- source:
--   arXiv:2411.03248v3, Theorem B.4, p. 27 (proof Appendix D.3, pp. 38-43)

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem B.4** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Theorem B.4,
p. 27, proved in Appendix D.3, pp. 38-43). "QuasiVI and GDAFixedPoint-Indep are in PPAD."

Both encoded promise search problems — QuasiVI (Problem 8, p. 13: `G, L, ϵ > 0`, `ν > 0`, a
`G`-Lipschitz operator circuit `F`, `L`-Lipschitz circuits `A` and `b`, `Q(z) ≠ ∅` on the cube;
answers are rational `z ∈ Q^ν(z)` with `F(z)ᵀ(z̃ − z) ≥ −ϵ` on `Q^ν(z)`) and GDAFixedPoint-Indep
(Problem 7, p. 12) — are total on their promise and reduce to End-of-the-Line by polynomial-time
search reductions.

**Formalization Note** Membership is `InPPAD`, the published `QuasiStrictNE.PPAD` (totality and a
`CardinalMatching.SearchReduces` reduction to End-of-the-Line). In QuasiVI, `b : [0,1]^d → ℝ^n` and
the relaxation vector `ν1` is `n`-dimensional (the printed `b : ℝ^n → ℝ^d`, `ν1_d` is ill-typed). -/
theorem theorem_B_4 :
    InPPAD (quasiVI fun _ => True) ∧ InPPAD (gdaFixedPointIndep fun _ => True) := by sorry

end CoupledMinMaxHardness

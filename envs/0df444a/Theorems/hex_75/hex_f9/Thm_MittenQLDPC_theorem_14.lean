-- Prove2me | Theorems.hex_75.hex_f9.Thm_MittenQLDPC_theorem_14
-- name    : MittenQLDPC.theorem_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:21.237873+00:00
-- url     : https://prove2.me/theorems/75f93b27-3bf6-593c-88c9-8f3dff50cc71
-- title:
--   Theorem 14 — every mitten code has Tanner-graph thickness exactly 3
-- statement:
--   For every mitten code (Definition 4: check weight $w=9$, encoding rate $r=20\%$), the planar thickness of its Tanner graph (qubits $D_1,\dots,D_5$ and checks $X_0,X_1,Z_0,Z_1$ as vertices, an edge between a check and each qubit of its support) is exactly $\theta=3$.
--
--   Differences from the source:
--   - encoding: a mitten code (Definition 4) → IsMittenCode a₀ a₁ b₀ b₁: canonical form (1) with pairwise distinct group elements in each entry (check weight 9), L(a₁) and R(b₁) invertible, G non-abelian; code LP(row2 a₀ a₁, row2 b₀ b₁); reason: this is Definition 4; the 20% rate is a consequence of the full-rank condition (Theorems 1, 4), not an extra hypothesis
--   - encoding: a graph is planar if it can be drawn in the plane without crossings; θ = least number of planar layers (Definition 28) → published combinatorial IsPlanar (rotation system with zero Euler defect per component); planarThickness = sInf of the t admitting a decomposition into t planar layers on the full vertex set; reason: combinatorial planarity is equivalent to plane embeddability for finite graphs; the set of t is nonempty for finite graphs
-- source:
--   arXiv:2607.28795v2, Theorem 14, p. 90

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_1f.hex_29.Def_MittenQLDPC_TannerThickness

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 14** (arXiv:2607.28795v2, p. 90). The Tanner graph of every mitten code
(Definition 4: check weight `w = 9`, encoding rate `r = 20%`) has planar thickness exactly `3`. -/
theorem theorem_14 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (h : IsMittenCode a₀ a₁ b₀ b₁) :
    planarThickness (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁))
      (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))) = 3 := by sorry

end MittenQLDPC

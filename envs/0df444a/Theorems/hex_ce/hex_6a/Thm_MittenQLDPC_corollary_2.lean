-- Prove2me | Theorems.hex_ce.hex_6a.Thm_MittenQLDPC_corollary_2
-- name    : MittenQLDPC.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:53.277478+00:00
-- url     : https://prove2.me/theorems/ce6a8327-c740-5334-91b3-a4c80dcc7996
-- title:
--   Corollary 2 — every mitten code has Tanner-graph thickness at least 3
-- statement:
--   For every mitten code (Definition 4: check weight $w=9$, encoding rate $r=20\%$), the planar thickness of its Tanner graph satisfies $\theta\ge3$.
--
--   Differences from the source:
--   - encoding: a mitten code (Definition 4) → IsMittenCode a₀ a₁ b₀ b₁: canonical form (1) with pairwise distinct group elements in each entry (check weight 9), L(a₁) and R(b₁) invertible, G non-abelian; code LP(row2 a₀ a₁, row2 b₀ b₁); reason: this is Definition 4; the 20% rate is a consequence of the full-rank condition (Theorems 1, 4), not an extra hypothesis
--   - encoding: a graph is planar if it can be drawn in the plane without crossings; θ = least number of planar layers (Definition 28) → published combinatorial IsPlanar (rotation system with zero Euler defect per component); planarThickness = sInf of the t admitting a decomposition into t planar layers on the full vertex set; reason: combinatorial planarity is equivalent to plane embeddability for finite graphs; the set of t is nonempty for finite graphs
-- source:
--   arXiv:2607.28795v2, Corollary 2, p. 90

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_1f.hex_29.Def_MittenQLDPC_TannerThickness

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Corollary 2** (arXiv:2607.28795v2, p. 90). The Tanner graph of every mitten code
(Definition 4: check weight `w = 9`, encoding rate `r = 20%`) has planar thickness `θ ≥ 3`. -/
theorem corollary_2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (h : IsMittenCode a₀ a₁ b₀ b₁) :
    3 ≤ planarThickness (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁))
      (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))) := by sorry

end MittenQLDPC

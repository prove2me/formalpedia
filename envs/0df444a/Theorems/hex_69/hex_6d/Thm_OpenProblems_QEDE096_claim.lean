-- Prove2me | Theorems.hex_69.hex_6d.Thm_OpenProblems_QEDE096_claim
-- name    : OpenProblems.QEDE096.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:52:19.427773+00:00
-- url     : https://prove2.me/theorems/696d9984-b55b-5b23-acfd-cc009ba05d3a
-- title:
--   Hat Ising universality
-- statement:
--   Let T be any hat tiling (tiling of ℂ by isometric copies, reflections allowed, of the Smith–Myers–Kaplan–Goodman-Strauss hat; all such tilings form the hull) and G its tile-adjacency graph (tiles sharing a boundary segment), with the J=1 ferromagnetic Ising model. Prove: there is β_c ∈ (0,∞), the same for all T, such that, with constants c, C, δ > 0 depending only on T: (a) the plus-state magnetization M_T(β,x) = 0 for all tiles x and 0 ≤ β ≤ β_c, and c(β−β_c)^{1/8} ≤ M_T(β,x) ≤ C(β−β_c)^{1/8} uniformly in x for β_c < β < β_c+δ; (b) for β_c−δ < β < β_c, χ_T(β) = sup_x Σ_y ⟨σ_xσ_y⟩_β satisfies c(β_c−β)^{−7/4} ≤ χ_T(β) ≤ C(β_c−β)^{−7/4}; (c) for β_c−δ < β < β_c, the inverse correlation length 1/ξ_T(β) = liminf_{|x−y|→∞} (−log⟨σ_xσ_y⟩_β/|x−y|) satisfies c(β_c−β) ≤ 1/ξ_T(β) ≤ C(β_c−β). Shared milestone: the existence of a common $\beta_c$ is also part (i) of QED-M148; it can be credited separately from the exponent bounds.
-- source:
--   QED open problem QED-E096, https://floration.github.io/QED/#QED-E096

import Mathlib
import Definitions.hex_ad.hex_18.Def_QED_E096

namespace OpenProblems.QEDE096
theorem claim : Claim := by sorry
end OpenProblems.QEDE096

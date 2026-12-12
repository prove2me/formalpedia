-- Prove2me | Theorems.hex_a3.hex_7f.Thm_MindUploadOpen_DirectionalGluing_component_menu
-- name    : MindUploadOpen.DirectionalGluing.component_menu
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T09:53:27.623046+00:00
-- url     : https://prove2.me/theorems/a37fbb90-2324-5b9a-90f8-e7b975596de3
-- title:
--   Theorem 1.4 — Restriction of a global fixed-point support to each part (component_menu)
-- statement:
--   Consider a nondegenerate admissible CTLN with uniform positive input and a simply embedded partition. For any global fixed-point support, its intersection with each part is either empty or a fixed-point support of the subcircuit on that part.
-- source:
--   Caitlyn Parmelee, Juliana Londono Alvarez, Carina Curto, Katherine Morrison, Sequential Attractors in Combinatorial Threshold-Linear Networks, arXiv:2107.10244v4 (2022-08-15), https://arxiv.org/html/2107.10244v4 ; SIAM Journal on Applied Dynamical Systems 21(2), 1597-1630, 2022, doi:10.1137/21M1445120. Theorem 1.4. Nondegeneracy from Appendix Definition 6.1 is explicit; the unit-input Cramer determinants used here are equivalent to the theta-input determinants because theta is positive.

import Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing

open MindUploadOpen.CTLNGrowth
open MindUploadOpen.DirectionalGluing

theorem MindUploadOpen.DirectionalGluing.component_menu
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hpartition : Partition P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n)) (hσ : FixedSupportIn B ε δ θ Finset.univ σ) :
    ∀ i, σ ∩ P i = ∅ ∨ FixedSupportIn B ε δ θ (P i) (σ ∩ P i) := by
  sorry

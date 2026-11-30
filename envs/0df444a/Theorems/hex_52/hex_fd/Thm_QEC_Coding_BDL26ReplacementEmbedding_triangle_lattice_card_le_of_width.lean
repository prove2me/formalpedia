-- Prove2me | Theorems.hex_52.hex_fd.Thm_QEC_Coding_BDL26ReplacementEmbedding_triangle_lattice_card_le_of_width
-- name    : QEC.Coding.BDL26ReplacementEmbedding.triangle_lattice_card_le_of_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:36:20.454502+00:00
-- url     : https://prove2.me/theorems/52fdbd22-5ee0-47ff-9917-815f55922be9
-- title:
--   BDL26 Replacement Embedding: triangle lattice card le of width
-- statement:
--   The finite count uses original side and segment-width hypotheses only.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1593-L1608
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1593-L1608

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.triangle_lattice_card_le_of_width (s : Finset (ℤ × ℤ)) (o b c z : E)
    {ell side delta : ℝ} (hell : 0 < ell) (hside : 0 < side) (hdelta : 0 < delta)
    (hb : side ≤ ‖b‖) (hc : side ≤ ‖c‖) (hbc : side ≤ ‖c - b‖)
    (hbL : ‖b‖ ≤ ell) (hcL : ‖c‖ ≤ ell)
    (hwidth : TriangleWidthAtLeast b c delta)
    (hmem : ∀ p ∈ s, dist (triangleLatticeAnchor o b c ell p) z ≤ 2) :
    (s.card : ℝ) ≤ 8 * Real.pi * ell ^ 2 / (side * delta) := by sorry

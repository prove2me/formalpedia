-- Prove2me | Theorems.hex_d7.hex_f2.Thm_QEC_Coding_BDL26ReplacementEmbedding_triangleAreaProduct_lower
-- name    : QEC.Coding.BDL26ReplacementEmbedding.triangleAreaProduct_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:35:33.712899+00:00
-- url     : https://prove2.me/theorems/d7f29763-b8d1-4bb8-83b5-85f97893372a
-- title:
--   BDL26 Replacement Embedding: triangle Area Product lower
-- statement:
--   Source segment width and original side lengths give the invariant denominator
--   needed by lattice packing; no altitude lower bound is assumed by the caller.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1542-L1585
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1542-L1585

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
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.triangleAreaProduct_lower {b c : E} {delta side : ℝ}
    (hside : 0 < side) (hdelta : 0 ≤ delta)
    (hb : side ≤ ‖b‖) (hc : side ≤ ‖c‖) (hbc : side ≤ ‖c - b‖)
    (hwidth : TriangleWidthAtLeast b c delta) :
    side * delta ≤ triangleAreaProduct b c := by sorry

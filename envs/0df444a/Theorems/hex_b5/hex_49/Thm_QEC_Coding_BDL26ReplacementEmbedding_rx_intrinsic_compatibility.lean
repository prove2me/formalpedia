-- Prove2me | Theorems.hex_b5.hex_49.Thm_QEC_Coding_BDL26ReplacementEmbedding_rx_intrinsic_compatibility
-- name    : QEC.Coding.BDL26ReplacementEmbedding.rx_intrinsic_compatibility
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T21:34:07.338198+00:00
-- url     : https://prove2.me/theorems/b5491af2-4dfb-4dda-816b-ead472de05ff
-- title:
--   BDL26 Replacement Embedding: rx intrinsic compatibility
-- statement:
--   The actual unshifted zero-cell inclusion commutes with the constructed successor map.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L3660-L3663
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L3660-L3663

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
open BDL26DecodingGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.rx_intrinsic_compatibility (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) (u : Vertex P) (v : RXZeroCell P S u) :
    rxVertexPoint P S J (rxZeroInclude P S u v) = rxIntrinsicPoint P S J u v := by sorry

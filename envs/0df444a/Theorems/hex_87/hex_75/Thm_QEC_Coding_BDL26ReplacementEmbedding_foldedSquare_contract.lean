-- Prove2me | Theorems.hex_87.hex_75.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_contract
-- name    : QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_contract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T01:52:35.939192+00:00
-- url     : https://prove2.me/theorems/8775282e-f8db-4cd8-acdc-dca5967eb6ca
-- title:
--   BDL26 Replacement Embedding: folded Square contract
-- statement:
--   Radial contraction about X commutes with either affine triangle of the folded face.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L687-L695
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L687-L695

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
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_contract (x q₀ q₁ z : E) (r u v : ℝ) (hr : 0 ≤ r) :
    foldedSquare x q₀ q₁ z (r * u) (r * v) =
      (1 - r) • x + r • foldedSquare x q₀ q₁ z u v := by sorry

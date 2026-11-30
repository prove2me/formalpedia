-- Prove2me | Theorems.hex_7b.hex_34.Thm_QEC_Coding_BDL26ReplacementEmbedding_pathStripFaceX_fine_upper
-- name    : QEC.Coding.BDL26ReplacementEmbedding.pathStripFaceX_fine_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T02:38:31.226203+00:00
-- url     : https://prove2.me/theorems/7b34cbb0-2708-4b5c-ae3d-8dbcbcecdd76
-- title:
--   BDL26 Replacement Embedding: path Strip Face X fine upper
-- statement:
--   The BDL26 Replacement Embedding construction uses the path Strip Face X fine upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1963-L1977
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1963-L1977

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

theorem QEC.Coding.BDL26ReplacementEmbedding.pathStripFaceX_fine_upper (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) (f : P.Face) (copy : BDL26FiniteTannerSquare.Two)
    (i : Fin S.half) (endpoint : BDL26FiniteTannerSquare.Two) :
    rxZeroPoint P S J (rxFaceX P S (pathStripFace P S f 1 copy i endpoint)) =
      facePoint P J f (2 * ((gridEndpoint i endpoint).val : ℝ) / S.ell) (contractionRatio S) := by sorry

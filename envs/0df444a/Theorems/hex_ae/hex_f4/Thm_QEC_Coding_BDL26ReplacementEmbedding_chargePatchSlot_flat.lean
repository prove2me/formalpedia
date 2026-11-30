-- Prove2me | Theorems.hex_ae.hex_f4.Thm_QEC_Coding_BDL26ReplacementEmbedding_chargePatchSlot_flat
-- name    : QEC.Coding.BDL26ReplacementEmbedding.chargePatchSlot_flat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:37:09.489985+00:00
-- url     : https://prove2.me/theorems/aef4257c-d778-4f33-9cfe-f2893912baf6
-- title:
--   BDL26 Replacement Embedding: charge Patch Slot flat
-- statement:
--   Slot charging agrees with the explicit fine-coordinate charging map.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1795-L1804
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1795-L1804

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

theorem QEC.Coding.BDL26ReplacementEmbedding.chargePatchSlot_flat (S : OddScale) (slot : PatchSlot S) :
    rawFlatCellEquiv S (patchSlotToRawFlat S (chargePatchSlot S slot)) =
      .inl (charge S (rawFlatCellEquiv S (patchSlotToRawFlat S slot))) := by sorry

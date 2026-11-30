-- Prove2me | Theorems.hex_64.hex_ef.Thm_GlobalTheory_DimDrop_dim_drop
-- name    : GlobalTheory.DimDrop.dim_drop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:48:51.267115+00:00
-- url     : https://prove2.me/theorems/64ef9c49-7c99-4a86-8cc0-d074b9d28c47
-- title:
--   Dim Drop: dim drop
-- statement:
--   The Dim Drop construction uses the dim drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopologicalKrullDimDropAndFiniteOfDimZero.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopologicalKrullDimDropAndFiniteOfDimZero.lean#L85-L92

import Mathlib
import Definitions.hex_e2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimDropAndFiniteOfDimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace Order
open GlobalTheory GlobalTheory.DimDrop

theorem GlobalTheory.DimDrop.dim_drop : ∀ (S : Type) [TopologicalSpace S] [NoetherianSpace S],
    (∀ (C : Set S) (d : ℕ), IsClosed C → topologicalKrullDim S ≤ d →
      (∀ Z ∈ irreducibleComponents S, (d : WithBot ℕ∞) ≤ topologicalKrullDim Z → ¬ Z ⊆ C) →
      topologicalKrullDim C < d) ∧
    (T0Space S → topologicalKrullDim S ≤ 0 → Finite S) := by sorry

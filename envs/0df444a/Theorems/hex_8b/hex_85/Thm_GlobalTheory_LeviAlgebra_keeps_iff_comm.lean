-- Prove2me | Theorems.hex_8b.hex_85.Thm_GlobalTheory_LeviAlgebra_keeps_iff_comm
-- name    : GlobalTheory.LeviAlgebra.keeps_iff_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:30:59.917416+00:00
-- url     : https://prove2.me/theorems/8b855740-d131-5675-bd16-b6bafb846ab3
-- title:
--   Levi Algebra: keeps iff comm
-- statement:
--   The Levi Algebra construction uses the keeps iff comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L190-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L190-L215

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}

theorem GlobalTheory.LeviAlgebra.keeps_iff_comm (W : Submodule ℂ (Fin n → ℂ)) (P : Matrix (Fin n) (Fin n) ℂ) (h0 : Pᴴ = P)
    (h1 : ∀ y, P *ᵥ y ∈ W) (h2 : ∀ y ∈ W, P *ᵥ y = y) (X : Matrix (Fin n) (Fin n) ℂ) :
    (∀ y ∈ W, X *ᵥ y ∈ W ∧ Xᴴ *ᵥ y ∈ W) ↔ X * P = P * X := by sorry

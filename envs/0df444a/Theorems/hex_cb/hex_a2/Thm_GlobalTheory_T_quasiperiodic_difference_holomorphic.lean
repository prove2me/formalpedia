-- Prove2me | Theorems.hex_cb.hex_a2.Thm_GlobalTheory_T_quasiperiodic_difference_holomorphic
-- name    : GlobalTheory.T.quasiperiodic_difference_holomorphic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:16.007065+00:00
-- url     : https://prove2.me/theorems/cba20e67-af7f-4b2b-b6a8-dcc13f75f79c
-- title:
--   T: quasiperiodic difference holomorphic
-- statement:
--   The T construction uses the quasiperiodic difference holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiperiodicDifferenceHolomorphicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiperiodicDifferenceHolomorphicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphic
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_7d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quasiperiodic_difference_holomorphic : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (f₁ f₂ : Pt E g → ℂ) (w₁ w₂ : E → Fin g → ℂ), IsOpen U → DifferentiableOn ℂ f₁ (cov U g) → DifferentiableOn ℂ f₂ (cov U g) → (∀ P ∈ cov U g, ∀ i : Fin g, f₁ (P.1, P.2 + Pi.single i 1) = f₁ P) → (∀ P ∈ cov U g, ∀ i : Fin g, f₂ (P.1, P.2 + Pi.single i 1) = f₂ P) → (∀ P ∈ cov U g, f₁ (P.1, P.2 + w₂ P.1) - f₁ P = f₂ (P.1, P.2 + w₁ P.1) - f₂ P) → ∀ b ∈ U, ∀ n : Fin g → ℤ, coef f₁ n b * (ch n (w₂ b) - 1) = coef f₂ n b * (ch n (w₁ b) - 1) := by sorry

-- Prove2me | Theorems.hex_6d.hex_5e.Thm_GlobalTheory_T_periodic_holomorphic_fourier_expansion
-- name    : GlobalTheory.T.periodic_holomorphic_fourier_expansion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:02.760933+00:00
-- url     : https://prove2.me/theorems/6d5e0d82-177c-544b-be38-e749ce47b621
-- title:
--   T: periodic holomorphic fourier expansion
-- statement:
--   The T construction uses the periodic holomorphic fourier expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicHolomorphicFourierExpansionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicHolomorphicFourierExpansionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_82.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansion
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansionStatement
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

theorem GlobalTheory.T.periodic_holomorphic_fourier_expansion : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ h (cov U g) → (∀ P ∈ cov U g, ∀ i : Fin g, h (P.1, P.2 + Pi.single i 1) = h P) → ∀ P ∈ cov U g, HasSum (fun n : Fin g → ℤ => coef h n P.1 * ch n P.2) (h P) := by sorry

-- Prove2me | Theorems.hex_57.hex_95.Thm_GlobalTheory_FactorDegreeZero_eq_of_eq_on_basis
-- name    : GlobalTheory.FactorDegreeZero.eq_of_eq_on_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:44:35.647558+00:00
-- url     : https://prove2.me/theorems/5795c832-436b-4401-9870-632a7aa42e65
-- title:
--   Factor Degree Zero: eq of eq on basis
-- statement:
--   The Factor Degree Zero construction uses the eq of eq on basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean#L65-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean#L65-L107

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.FactorDegreeZero.eq_of_eq_on_basis {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (j j' : Fl g → Pt E g → ℂ)
    (hj : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, j (l + l') P = j l (transl τ l' P) * j l' P)
    (hj0 : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j l P ≠ 0)
    (hj' : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, j' (l + l') P = j' l (transl τ l' P) * j' l' P)
    (hj0' : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j' l P ≠ 0)
    (hgen : ∀ i, ∀ P ∈ cov U g, j (Pi.single i 1) P = j' (Pi.single i 1) P) :
    ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j l P = j' l P := by sorry

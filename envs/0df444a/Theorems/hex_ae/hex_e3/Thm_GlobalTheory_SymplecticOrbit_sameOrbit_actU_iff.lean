-- Prove2me | Theorems.hex_ae.hex_e3.Thm_GlobalTheory_SymplecticOrbit_sameOrbit_actU_iff
-- name    : GlobalTheory.SymplecticOrbit.sameOrbit_actU_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:20.317323+00:00
-- url     : https://prove2.me/theorems/aee3345a-920c-4ee5-944d-78e7bc50e386
-- title:
--   Symplectic Orbit: same Orbit act U iff
-- statement:
--   The Symplectic Orbit construction uses the same Orbit act U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L202-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L202-L236

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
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
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}

theorem GlobalTheory.SymplecticOrbit.sameOrbit_actU_iff : ∀ g : ℕ, ∀ γ : Sp g, (∀ i k, ∃ r : ℚ, γ.mat i k = r) →
    ∀ M : Submodule ℤ (Fl g), IsRatLat M → IsRatLat (latAct M γ) ∧
      ∀ P ∈ cov (siegel g) g, ∀ Q ∈ cov (siegel g) g,
        SameOrbit tauU M P Q ↔ SameOrbit tauU (latAct M γ) (actU γ P) (actU γ Q) := by sorry

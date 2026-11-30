-- Prove2me | Theorems.hex_d0.hex_57.Thm_GlobalTheory_IwaInt_lintegral_equivariant_left_invariant
-- name    : GlobalTheory.IwaInt.lintegral_equivariant_left_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:31.177878+00:00
-- url     : https://prove2.me/theorems/d0578b25-e4e1-5c9d-88b3-8894ad3abd25
-- title:
--   Iwa Int: lintegral equivariant left invariant
-- statement:
--   The Iwa Int construction uses the lintegral equivariant left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L12-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L12-L136

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL

theorem GlobalTheory.IwaInt.lintegral_equivariant_left_invariant : ∀ (G K B : Type) [Group G] [Group K] [Group B] [MeasurableSpace G] [MeasurableSpace K] [MeasurableSpace B]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableMul₂ B] [MeasurableInv B] [MeasurableMul K]
    (i : K →* G) (j : B →* G) (β : G → B) (ν : Measure K) (lam : Measure G) (μ : Measure B) (D : B → ENNReal),
    Measurable i → Measurable j → Measurable β →
    (∀ x, ∃ k, x = i k * j (β x)) → (∀ x b, β (x * j b) = β x * b) → (∀ k x, β (i k * x) = β x) →
    IsProbabilityMeasure ν → ν.IsMulRightInvariant →
    SigmaFinite lam → lam ≠ 0 → lam.IsMulLeftInvariant → (∀ b, Measure.map (fun x => x * j b) lam = lam) →
    SigmaFinite μ → μ ≠ 0 → μ.IsMulLeftInvariant →
    Measurable D → (∀ b, D b ≠ 0 ∧ D b ≠ ⊤) → (∀ a b, D (a * b) = D a * D b) →
    (∀ b, μ = D b • Measure.map (fun x => x * b) μ) →
    ∀ H : G → ENNReal, Measurable H → (∀ x b, H (x * j b) = H x * D b) →
    ∀ y : G, ∫⁻ k, H (y * i k) ∂ν = ∫⁻ k, H (i k) ∂ν := by sorry

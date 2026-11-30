-- Prove2me | Theorems.hex_49.hex_52.Thm_GlobalTheory_IsotOrth_orth_or_equiv
-- name    : GlobalTheory.IsotOrth.orth_or_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:19.92783+00:00
-- url     : https://prove2.me/theorems/4952640b-c0af-5d5b-8e22-946bba24ff35
-- title:
--   Isot Orth: orth or equiv
-- statement:
--   The Isot Orth construction uses the orth or equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L260-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L260-L348

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.IsotOrth.orth_or_equiv (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    {X X' : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    (σ : G → Module.End ℂ X) (σ' : G → Module.End ℂ X')
    (hirr : ∀ W : Submodule ℂ X, (∀ g, ∀ f ∈ W, σ g f ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr' : ∀ W : Submodule ℂ X', (∀ g, ∀ f ∈ W, σ' g f ∈ W) → W = ⊥ ∨ W = ⊤)
    (Φ : X →ₗ[ℂ] V) (Φ' : X' →ₗ[ℂ] V) (hΦ : ∀ g f, Φ (σ g f) = ρ g (Φ f)) (hΦ' : ∀ g f, Φ' (σ' g f) = ρ g (Φ' f))
    (hproj : ∀ f, ∃ a, ∀ f', inner ℂ (Φ f - Φ' a) (Φ' f') = 0) :
    (∀ f f', inner ℂ (Φ f) (Φ' f') = 0) ∨ ∃ T : X ≃ₗ[ℂ] X', ∀ g f, T (σ g f) = σ' g (T f) := by sorry

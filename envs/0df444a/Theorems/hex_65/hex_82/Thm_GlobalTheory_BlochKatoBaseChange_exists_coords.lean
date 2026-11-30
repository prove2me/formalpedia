-- Prove2me | Theorems.hex_65.hex_82.Thm_GlobalTheory_BlochKatoBaseChange_exists_coords
-- name    : GlobalTheory.BlochKatoBaseChange.exists_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:30:54.326146+00:00
-- url     : https://prove2.me/theorems/658283ed-8f69-581f-aa3b-db92f05e47b1
-- title:
--   Bloch Kato Base Change: exists coords
-- statement:
--   The Bloch Kato Base Change construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalCoefficientChangeCompareIntegral.lean#L162-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalCoefficientChangeCompareIntegral.lean#L162-L188

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompareIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open Formalism.WeaklyAdmissibleFiltrations GlobalTheory.TwistedSelmerCompare
open GlobalTheory GlobalTheory.BlochKatoBaseChange

theorem GlobalTheory.BlochKatoBaseChange.exists_coords {O₀ O : Type} [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [CommRing O]
    [IsDomain O] (l : ℕ) [Fact l.Prime] [Algebra ℤ_[l] O₀] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (f : O₀ →+* O) (hf : Function.Injective f)
    (hz : ∀ z : ℤ_[l], f (algebraMap ℤ_[l] O₀ z) = algebraMap ℤ_[l] O z) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → O) (p : ι → FractionRing O →+ FractionRing O₀),
      (∀ a y x, p a (fracMap f hf y * x) = y * p a x) ∧
      (∀ a (c : O), ∃ d : O₀, p a (algebraMap O _ c) = algebraMap O₀ _ d) ∧
      ∀ x, ∑ a, b a • fracMap f hf (p a x) = x := by sorry

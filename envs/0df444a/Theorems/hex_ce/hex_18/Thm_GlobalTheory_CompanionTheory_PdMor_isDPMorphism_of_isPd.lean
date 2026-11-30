-- Prove2me | Theorems.hex_ce.hex_18.Thm_GlobalTheory_CompanionTheory_PdMor_isDPMorphism_of_isPd
-- name    : GlobalTheory.CompanionTheory.PdMor.isDPMorphism_of_isPd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:15.700138+00:00
-- url     : https://prove2.me/theorems/ce180d0c-3981-5b20-b04a-4e68db647fd5
-- title:
--   Pd Mor: is DPMorphism of is Pd
-- statement:
--   The Pd Mor construction uses the is DPMorphism of is Pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerMorphismCompatible.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerMorphismCompatible.lean#L8-L29

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_fa.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerMorphismCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PdMor

theorem GlobalTheory.CompanionTheory.PdMor.isDPMorphism_of_isPd : ∀ {S : Type} [CommRing S] {S' E E' : Type} [CommRing S'] [CommRing E] [CommRing E'] (π : S →+* E) (π' : S' →+* E') (I : Ideal S) (I' : Ideal S') {J : Ideal E} {J' : Ideal E'} (δ : DividedPowers J) (δ' : DividedPowers J') (F₀ : S →+* S') (F : E →+* E'), Function.Surjective π → PdI I → IsPd π I δ → IsPd π' I' δ' → (∀ x ∈ I, F₀ x ∈ I') → (∀ x, F (π x) = π' (F₀ x)) → DividedPowers.IsDPMorphism δ δ' F := by sorry

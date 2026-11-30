-- Prove2me | Theorems.hex_59.hex_d7.Thm_GlobalTheory_CompanionTheory_QDerivative_exists_nilpotent_ideal
-- name    : GlobalTheory.CompanionTheory.QDerivative.exists_nilpotent_ideal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:07.961137+00:00
-- url     : https://prove2.me/theorems/59d7f366-f119-5c1c-b2f3-879a9cf75ceb
-- title:
--   QDerivative: exists nilpotent ideal
-- statement:
--   The QDerivative construction uses the exists nilpotent ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConnectionOnDividedPowerBasis.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConnectionOnDividedPowerBasis.lean#L73-L91

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]

theorem GlobalTheory.CompanionTheory.QDerivative.exists_nilpotent_ideal (p q : B) (ν : ℕ → B) (hp : IsNilpotent p) (hq : IsNilpotent (q - 1))
    (hν : ∀ m, 2 ≤ m → IsNilpotent (ν m)) (hN : ∃ N, ∀ m, N ≤ m → ν m = 0) :
    ∃ J : Ideal B, IsNilpotent J ∧ p ∈ J ∧ q - 1 ∈ J ∧ ∀ m, 2 ≤ m → ν m ∈ J := by sorry

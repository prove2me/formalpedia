-- Prove2me | Theorems.hex_c4.hex_88.Thm_GlobalTheory_CompanionTheory_GoodBaseChange_good_baseChange
-- name    : GlobalTheory.CompanionTheory.GoodBaseChange.good_baseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:18.041477+00:00
-- url     : https://prove2.me/theorems/c4881289-88c2-513d-8cc1-f59dc54d4f28
-- title:
--   Good Base Change: good base Change
-- statement:
--   The Good Base Change construction uses the good base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GoodBaseChange.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GoodBaseChange.lean#L7-L45

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_f8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodBaseChange

theorem GlobalTheory.CompanionTheory.GoodBaseChange.good_baseChange : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (r : ℕ → A) (K₁ K₀ : Type) [AddCommGroup K₁] [Module A K₁] [AddCommGroup K₀] [Module A K₀] (d : K₁ →ₗ[A] K₀), Good p r d → Good p (fun k => algebraMap A B (r k)) (d.baseChange B) := by sorry

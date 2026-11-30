-- Prove2me | Theorems.hex_50.hex_41.Thm_GlobalTheory_CompanionTheory_SurjPass_absolutely_closed_comparable_surjective
-- name    : GlobalTheory.CompanionTheory.SurjPass.absolutely_closed_comparable_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:58.752233+00:00
-- url     : https://prove2.me/theorems/50419aec-4d06-53a8-98ca-17ee0ef5d431
-- title:
--   Surj Pass: absolutely closed comparable surjective
-- statement:
--   The Surj Pass construction uses the absolutely closed comparable surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectivePreservesClosednessComparability.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectivePreservesClosednessComparability.lean#L34-L37

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_d2.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectivePreservesClosednessComparability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjPass

theorem GlobalTheory.CompanionTheory.SurjPass.absolutely_closed_comparable_surjective : ∀ {S : Type} [CommRing S] {T : Type} [CommRing T] (φ : S →+* T),
    Function.Surjective φ → (Aic S → Aic T) ∧ (Val0 S → Val0 T) := by sorry

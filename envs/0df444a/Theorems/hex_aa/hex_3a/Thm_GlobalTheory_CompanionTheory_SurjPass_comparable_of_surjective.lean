-- Prove2me | Theorems.hex_aa.hex_3a.Thm_GlobalTheory_CompanionTheory_SurjPass_comparable_of_surjective
-- name    : GlobalTheory.CompanionTheory.SurjPass.comparable_of_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:52.067885+00:00
-- url     : https://prove2.me/theorems/aa3a1ac5-2b1e-43d1-af15-8cbaba0662a7
-- title:
--   Surj Pass: comparable of surjective
-- statement:
--   The Surj Pass construction uses the comparable of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectivePreservesClosednessComparability.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectivePreservesClosednessComparability.lean#L18-L32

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

theorem GlobalTheory.CompanionTheory.SurjPass.comparable_of_surjective {S : Type} [CommRing S] {T : Type} [CommRing T] (φ : S →+* T)
    (hφ : Function.Surjective φ) (h : Val0 S) : Val0 T := by sorry

-- Prove2me | Theorems.hex_4f.hex_0b.Thm_GlobalTheory_CompanionTheory_LevelOne_isNoetherian_of_surj
-- name    : GlobalTheory.CompanionTheory.LevelOne.isNoetherian_of_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:59:54.352488+00:00
-- url     : https://prove2.me/theorems/4f0bb919-8e98-57db-bb5a-4208946d8b42
-- title:
--   Level One: is Noetherian of surj
-- statement:
--   The Level One construction uses the is Noetherian of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthWittCohomology.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthWittCohomology.lean#L36-L52

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_bf.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthWittCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelOne
universe w w'

theorem GlobalTheory.CompanionTheory.LevelOne.isNoetherian_of_surj {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] (h : Function.Surjective (algebraMap R S)) [IsNoetherian S M] : IsNoetherian R M := by sorry

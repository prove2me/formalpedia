-- Prove2me | Theorems.hex_c3.hex_65.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_of_surjective
-- name    : GlobalTheory.CompanionTheory.CechSerre.serre_of_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:14:20.190162+00:00
-- url     : https://prove2.me/theorems/c3652074-a99b-5c9c-ac33-5b81a49dbae8
-- title:
--   Cech Serre: serre of surjective
-- statement:
--   The Cech Serre construction uses the serre of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L81-L89

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (𝒮 : Serre.{w} R)

theorem GlobalTheory.CompanionTheory.CechSerre.serre_of_surjective {M N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hM : 𝒮.P M) : 𝒮.P N := by sorry

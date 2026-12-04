-- Prove2me | Theorems.hex_da.hex_7c.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_step
-- name    : GlobalTheory.CompanionTheory.CechSerre.serre_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:06:49.843788+00:00
-- url     : https://prove2.me/theorems/da7c23ef-75b0-57be-97ea-276c34895581
-- title:
--   Cech Serre: serre step
-- statement:
--   The Cech Serre construction uses the serre step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L95-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L95-L117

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

theorem GlobalTheory.CompanionTheory.CechSerre.serre_step {Z H E : Type w} [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H] [AddCommGroup E] [Module R E]
    (c : Z →ₗ[R] H) (ψ : Z →ₗ[R] E) (B : Submodule R H) (hk : ∀ z, ψ z = 0 → c z ∈ B)
    (hB : 𝒮.P B) (hE : 𝒮.P E) : 𝒮.P (LinearMap.range c) := by sorry

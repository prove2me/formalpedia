-- Prove2me | Theorems.hex_99.hex_51.Thm_GlobalTheory_CompanionTheory_ChartAlg_dpow_mem_map
-- name    : GlobalTheory.CompanionTheory.ChartAlg.dpow_mem_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:50.053544+00:00
-- url     : https://prove2.me/theorems/9951bd46-f6b3-54d4-a6d0-c7cda4ffbcb8
-- title:
--   Chart Alg: dpow mem map
-- statement:
--   The Chart Alg construction uses the dpow mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L177-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L177-L198

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
variable {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I)

theorem GlobalTheory.CompanionTheory.ChartAlg.dpow_mem_map (f : R →+* B) (δ : DividedPowers (I.map f)) (h : IsDPMorphism γ δ f) {x : B}
    (hx : x ∈ I.map f) : ∀ n, δ.dpow n x ∈ (pdP γ n).map f := by sorry

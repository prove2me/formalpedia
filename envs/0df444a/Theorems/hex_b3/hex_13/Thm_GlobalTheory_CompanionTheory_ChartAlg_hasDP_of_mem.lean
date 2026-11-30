-- Prove2me | Theorems.hex_b3.hex_13.Thm_GlobalTheory_CompanionTheory_ChartAlg_hasDP_of_mem
-- name    : GlobalTheory.CompanionTheory.ChartAlg.hasDP_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:48.332434+00:00
-- url     : https://prove2.me/theorems/b313c383-69ff-5e0f-ac1c-5b2466961a23
-- title:
--   Chart Alg: has DP of mem
-- statement:
--   The Chart Alg construction uses the has DP of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L31-L52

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
variable {B : Type} [CommRing B]

theorem GlobalTheory.CompanionTheory.ChartAlg.hasDP_of_mem {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I) (f : R →+* B) {x : B}
    (hx : x ∈ I.map f) : HasDP (I.map f) x := by sorry

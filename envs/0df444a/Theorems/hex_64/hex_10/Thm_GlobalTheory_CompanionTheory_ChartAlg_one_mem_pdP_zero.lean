-- Prove2me | Theorems.hex_64.hex_10.Thm_GlobalTheory_CompanionTheory_ChartAlg_one_mem_pdP_zero
-- name    : GlobalTheory.CompanionTheory.ChartAlg.one_mem_pdP_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:49.593982+00:00
-- url     : https://prove2.me/theorems/6410b391-533a-5b45-baa1-a247528a384c
-- title:
--   Chart Alg: one mem pd P zero
-- statement:
--   The Chart Alg construction uses the one mem pd P zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L158-L159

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

theorem GlobalTheory.CompanionTheory.ChartAlg.one_mem_pdP_zero : (1 : B) ∈ pdP δ 0 := by sorry

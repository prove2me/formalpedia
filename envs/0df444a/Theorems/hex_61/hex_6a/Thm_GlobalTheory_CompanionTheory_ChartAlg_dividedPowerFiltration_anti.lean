-- Prove2me | Theorems.hex_61.hex_6a.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_anti
-- name    : GlobalTheory.CompanionTheory.ChartAlg.dividedPowerFiltration_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:53.869034+00:00
-- url     : https://prove2.me/theorems/616af0ee-8b7f-542b-b7dd-4c5912f0fb21
-- title:
--   Chart Alg: divided Power Filtration anti
-- statement:
--   The Chart Alg construction uses the divided Power Filtration anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L142-L143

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

theorem GlobalTheory.CompanionTheory.ChartAlg.dividedPowerFiltration_anti {a b : ℕ} (h : a ≤ b) : pdP δ b ≤ pdP δ a := by sorry

-- Prove2me | Theorems.hex_86.hex_ad.Thm_GlobalTheory_CompanionTheory_GrForm_FrameEx_dividedPowerFiltration_dividedPowersBot
-- name    : GlobalTheory.CompanionTheory.GrForm.FrameEx.dividedPowerFiltration_dividedPowersBot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:32.591748+00:00
-- url     : https://prove2.me/theorems/86adcc33-dd82-5a24-a5c8-01105cd7fd7e
-- title:
--   Frame Ex: divided Power Filtration divided Powers Bot
-- statement:
--   The Frame Ex construction uses the divided Power Filtration divided Powers Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFormFrame.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFormFrame.lean#L12-L32

import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrForm GlobalTheory.CompanionTheory.GrForm.FrameEx

theorem GlobalTheory.CompanionTheory.GrForm.FrameEx.dividedPowerFiltration_dividedPowersBot (O : Type) [CommRing O] {n : ℕ} (hn : n ≠ 0) :
    pdP (dividedPowersBot O) n = ⊥ := by sorry

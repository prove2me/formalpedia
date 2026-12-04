-- Prove2me | Theorems.hex_5c.hex_b5.Thm_GlobalTheory_CompanionTheory_BruhatCell_selE_mul_transpose
-- name    : GlobalTheory.CompanionTheory.BruhatCell.selE_mul_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:41:29.753742+00:00
-- url     : https://prove2.me/theorems/5cb55820-7b03-4fb3-9625-52370948b528
-- title:
--   Bruhat Cell: sel E mul transpose
-- statement:
--   The Bruhat Cell construction uses the sel E mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianBlockSolutionExists.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianBlockSolutionExists.lean#L17-L29

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_03.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.BruhatCell.selE_mul_transpose {r n : ℕ} (hr : r ≤ n) :
    selE K r n * (selE K r n)ᵀ = 1 := by sorry

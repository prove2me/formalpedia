-- Prove2me | Theorems.hex_66.hex_58.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_sub
-- name    : GlobalTheory.CompanionTheory.BruhatCell.cT_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:34.749387+00:00
-- url     : https://prove2.me/theorems/6658f530-f6ca-5e63-bffe-adc57cc2f52d
-- title:
--   Bruhat Cell: c T sub
-- statement:
--   The Bruhat Cell construction uses the c T sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBlockMatrixTwoByTwoFinEq.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBlockMatrixTwoByTwoFinEq.lean#L73-L75

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]
variable (σ : K →+* K)

theorem GlobalTheory.CompanionTheory.BruhatCell.cT_sub {a b : ℕ} (x y : Matrix (Fin a) (Fin b) K) : cT σ (x - y) = cT σ x - cT σ y := by sorry

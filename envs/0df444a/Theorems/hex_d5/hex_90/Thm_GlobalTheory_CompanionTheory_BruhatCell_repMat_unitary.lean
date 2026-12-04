-- Prove2me | Theorems.hex_d5.hex_90.Thm_GlobalTheory_CompanionTheory_BruhatCell_repMat_unitary
-- name    : GlobalTheory.CompanionTheory.BruhatCell.repMat_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:12.626322+00:00
-- url     : https://prove2.me/theorems/d590f814-e29a-43e4-8f1a-8939b1491036
-- title:
--   Bruhat Cell: rep Mat unitary
-- statement:
--   The Bruhat Cell construction uses the rep Mat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBruhatDecomposition.lean#L32-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBruhatDecomposition.lean#L32-L59

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_6f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransformStatement
import Definitions.hex_93.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SameSpanTransferMatricesStatement
import Definitions.hex_e2.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExistsStatement
import Definitions.hex_b1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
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

theorem GlobalTheory.CompanionTheory.BruhatCell.repMat_unitary (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) {n r : ℕ} (b : Matrix (Fin r) (Fin r) K)
    (a : Matrix (Fin n) (Fin n) K) (hb : cT σ b = b) (ha : IsUnit a.det) :
    IsUnit (repMat σ b a).det ∧ IsUnitary σ (Jm K n) (repMat σ b a) := by sorry

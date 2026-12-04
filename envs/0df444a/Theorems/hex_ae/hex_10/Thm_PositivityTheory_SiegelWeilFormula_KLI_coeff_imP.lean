-- Prove2me | Theorems.hex_ae.hex_10.Thm_PositivityTheory_SiegelWeilFormula_KLI_coeff_imP
-- name    : PositivityTheory.SiegelWeilFormula.KLI.coeff_imP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:22.942673+00:00
-- url     : https://prove2.me/theorems/ae100309-a904-5f28-a7ea-8c3cd3e21def
-- title:
--   KLI: coeff im P
-- statement:
--   The KLI construction uses the coeff im P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/EqZeroOfEvalReal.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/EqZeroOfEvalReal.lean#L41-L48

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzPolyMulGauss
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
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
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
variable {σ : Type}

theorem PositivityTheory.SiegelWeilFormula.KLI.coeff_imP (p : MvPolynomial σ ℂ) (k : σ →₀ ℕ) : MvPolynomial.coeff k (imaginary p) = (MvPolynomial.coeff k p).im := by sorry

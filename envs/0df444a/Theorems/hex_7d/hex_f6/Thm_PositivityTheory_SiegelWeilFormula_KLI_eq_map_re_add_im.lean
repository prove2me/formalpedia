-- Prove2me | Theorems.hex_7d.hex_f6.Thm_PositivityTheory_SiegelWeilFormula_KLI_eq_map_re_add_im
-- name    : PositivityTheory.SiegelWeilFormula.KLI.eq_map_re_add_im
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:26.148487+00:00
-- url     : https://prove2.me/theorems/7df60ec1-02e8-535a-8e18-89f4a6e25155
-- title:
--   KLI: eq map re add im
-- statement:
--   The KLI construction uses the eq map re add im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/EqZeroOfEvalReal.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/EqZeroOfEvalReal.lean#L57-L62

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzPolyMulGauss
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem PositivityTheory.SiegelWeilFormula.KLI.eq_map_re_add_im (p : MvPolynomial σ ℂ) :
    p = MvPolynomial.map (algebraMap ℝ ℂ) (reP p) + MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imaginary p) := by sorry

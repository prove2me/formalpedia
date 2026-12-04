-- Prove2me | Theorems.hex_50.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_KLI_nbG_inv_val
-- name    : PositivityTheory.SiegelWeilFormula.KLI.nbG_inv_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:00:34.566733+00:00
-- url     : https://prove2.me/theorems/50c56ef5-9ad6-5bab-a4bd-ad2b6304752b
-- title:
--   KLI: nb G inv val
-- statement:
--   The KLI construction uses the nb G inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L338-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L338-L343

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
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

theorem PositivityTheory.SiegelWeilFormula.KLI.nbG_inv_val (t : ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 (((-t : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry

-- Prove2me | Theorems.hex_ba.hex_4e.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_Nq_sq
-- name    : PositivityTheory.Rg.Sw.HSt.LoweringDerivative.Nq_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:19:21.890258+00:00
-- url     : https://prove2.me/theorems/ba4e95c2-3acf-5cbc-83e4-6040791fc98b
-- title:
--   Lowering Derivative: Nq sq
-- statement:
--   The Lowering Derivative construction uses the Nq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/InverseFirstBlockEqConjTranspose.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/InverseFirstBlockEqConjTranspose.lean#L52-L57

import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_79.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_InGBlocks
import Definitions.hex_a0.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.LoweringDerivative.Nq_sq (Q : Matrix (Fin n) (Fin n) ℂ) : Nq Q * Nq Q = 0 := by sorry

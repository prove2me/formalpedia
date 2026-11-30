-- Prove2me | Theorems.hex_d7.hex_56.Thm_GlobalTheory_Deep_ptBound_of_decGap
-- name    : GlobalTheory.Deep.ptBound_of_decGap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:44:46.458654+00:00
-- url     : https://prove2.me/theorems/d7563793-7a10-5e2b-a41a-24fa49467098
-- title:
--   Deep: pt Bound of dec Gap
-- statement:
--   The Deep construction uses the pt Bound of dec Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PtBoundOfDecGap.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PtBoundOfDecGap.lean#L13-L51

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_ea.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtBoundOfDecGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.Deep

theorem GlobalTheory.Deep.ptBound_of_decGap : GlobalTheory.DSId.DecGap → GlobalTheory.Deep.PtBound := by sorry

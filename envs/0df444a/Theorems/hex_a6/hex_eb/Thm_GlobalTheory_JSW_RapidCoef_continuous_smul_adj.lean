-- Prove2me | Theorems.hex_a6.hex_eb.Thm_GlobalTheory_JSW_RapidCoef_continuous_smul_adj
-- name    : GlobalTheory.JSW.RapidCoef.continuous_smul_adj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:12:15.078735+00:00
-- url     : https://prove2.me/theorems/a6eb4000-d2e7-5e35-81d9-0f1e1b430f28
-- title:
--   Rapid Coef: continuous smul adj
-- statement:
--   The Rapid Coef construction uses the continuous smul adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L26-L28

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.JSW.RapidCoef
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.JSW.RapidCoef.continuous_smul_adj : Continuous fun q : Cinf E × Lie E a => toL (q.1 • (Matrix.of q.2).adjugate) := by sorry

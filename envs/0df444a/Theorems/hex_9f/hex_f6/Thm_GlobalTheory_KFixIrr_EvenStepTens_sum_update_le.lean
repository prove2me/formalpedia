-- Prove2me | Theorems.hex_9f.hex_f6.Thm_GlobalTheory_KFixIrr_EvenStepTens_sum_update_le
-- name    : GlobalTheory.KFixIrr.EvenStepTens.sum_update_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:02.103428+00:00
-- url     : https://prove2.me/theorems/9ff66131-d58b-54d5-b697-405a6261e69c
-- title:
--   Even Step Tens: sum update le
-- statement:
--   The Even Step Tens construction uses the sum update le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L32-L40

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.EvenStepTens.sum_update_le (h : ι → Formalism.BasicNotions.TH.Pol P Q R S) (e : ι → ℕ) (hh : ∀ v, (h v).totalDegree ≤ e v) (w : ι)
    (g' : Formalism.BasicNotions.TH.Pol P Q R S) (k : ℕ) (hg' : g'.totalDegree ≤ k) :
    ∑ v, (Function.update h w g' v).totalDegree ≤ k + ∑ v ∈ Finset.univ.erase w, e v := by sorry

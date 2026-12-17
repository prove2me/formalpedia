-- Prove2me | Theorems.hex_9f.hex_4d.Thm_GlobalTheory_LineForm_OmReal_repr_ofValues
-- name    : GlobalTheory.LineForm.OmReal.repr_ofValues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:37:09.62216+00:00
-- url     : https://prove2.me/theorems/9f4d9377-6b7c-5bef-864b-989dd279ba84
-- title:
--   Om Real: repr of Values
-- statement:
--   The Om Real construction uses the repr of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L64-L67

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.OmReal
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
variable {n : ℕ}

theorem GlobalTheory.LineForm.OmReal.repr_ofValues (α : V n → V n → ℂ) (S : Finset (Fin (n + n))) :
    (bas n).repr (ofValues α : Alt n) S =
      ∑ a, ∑ b, α (coordVec a) (coordVec b) * (bas n).repr (dz a * dzb b) S := by sorry

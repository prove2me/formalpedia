-- Prove2me | Theorems.hex_da.hex_d1.Thm_GlobalTheory_WeightOrderLemmas_fac_add
-- name    : GlobalTheory.WeightOrderLemmas.fac_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:50.129601+00:00
-- url     : https://prove2.me/theorems/dad13de8-def4-5392-b6f0-b3d6f083f043
-- title:
--   Weight Order Lemmas: fac add
-- statement:
--   The Weight Order Lemmas construction uses the fac add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L173-L180

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ : Type} [Fintype σ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.fac_add (m : σ →₀ ℕ) (v : σ) : fac (m + Finsupp.single v 1) = fac m * (m v + 1) := by sorry

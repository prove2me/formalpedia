-- Prove2me | Theorems.hex_da.hex_1d.Thm_GlobalTheory_WeightOrderLemmas_aeval_scale
-- name    : GlobalTheory.WeightOrderLemmas.aeval_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:31:19.354844+00:00
-- url     : https://prove2.me/theorems/da1dc842-d6fd-5ff5-a0a7-5012191db5f6
-- title:
--   Weight Order Lemmas: aeval scale
-- statement:
--   The Weight Order Lemmas construction uses the aeval scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L278-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L278-L285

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
variable {σ ρ : Type} [Fintype ρ] [DecidableEq ρ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.aeval_scale {A : Type} [CommRing A] [Algebra K A] {w : σ → ρ} {a : ρ → ℕ} {P : MvPolynomial σ K}
    (hP : Deg w a P) (t : ρ → A) (x : σ → A) :
    aeval (fun v => t (w v) * x v) P = (∏ r, t r ^ a r) * aeval x P := by sorry

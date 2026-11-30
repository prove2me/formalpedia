-- Prove2me | Theorems.hex_85.hex_60.Thm_GlobalTheory_WeightOrderLemmas_coeff_scale
-- name    : GlobalTheory.WeightOrderLemmas.coeff_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:25.986131+00:00
-- url     : https://prove2.me/theorems/8560d979-3c05-5739-8690-11580fa1339c
-- title:
--   Weight Order Lemmas: coeff scale
-- statement:
--   The Weight Order Lemmas construction uses the coeff scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L287-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L287-L298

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

theorem GlobalTheory.WeightOrderLemmas.coeff_scale (w : σ → ρ) (t : ρ → K) (m : σ →₀ ℕ) (P : MvPolynomial σ K) :
    coeff m (aeval (fun v => (C (t (w v)) * X v : MvPolynomial σ K)) P) =
      (∏ r, t r ^ (Finsupp.weight (fun v => (Pi.single (w v) 1 : ρ → ℕ)) m r)) * coeff m P := by sorry

-- Prove2me | Theorems.hex_a8.hex_b2.Thm_GlobalTheory_WeightOrderLemmas_prod_pow_weight
-- name    : GlobalTheory.WeightOrderLemmas.prod_pow_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:27.466396+00:00
-- url     : https://prove2.me/theorems/a8b2fdbf-f07e-5bca-828f-863affbc0e4a
-- title:
--   Weight Order Lemmas: prod pow weight
-- statement:
--   The Weight Order Lemmas construction uses the prod pow weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L256-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L256-L268

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.WeightOrderLemmas.prod_pow_weight {A : Type} [CommRing A] (w : σ → ρ) (t : ρ → A) (m : σ →₀ ℕ) :
    m.prod (fun v e => t (w v) ^ e) = ∏ r, t r ^ (Finsupp.weight (fun v => (Pi.single (w v) 1 : ρ → ℕ)) m r) := by sorry

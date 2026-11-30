-- Prove2me | Theorems.hex_99.hex_7e.Thm_GlobalTheory_WeightOrderLemmas_nzd_of_groebner
-- name    : GlobalTheory.WeightOrderLemmas.nzd_of_groebner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:26.374592+00:00
-- url     : https://prove2.me/theorems/997e4379-4068-50ea-b035-55d83f1ac198
-- title:
--   Weight Order Lemmas: nzd of groebner
-- statement:
--   The Weight Order Lemmas construction uses the nzd of groebner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L109-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L109-L126

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
variable {σ : Type}
variable {K : Type} [Field K] (m : MonomialOrder.{0,0} σ)

theorem GlobalTheory.WeightOrderLemmas.nzd_of_groebner {ι : Type} [Finite ι] (f : ι → MvPolynomial σ K) (hf : ∀ i, f i ≠ 0)
    (hd : ∀ i j, i ≠ j → ∀ v, m.degree (f i) v = 0 ∨ m.degree (f j) v = 0)
    (D : MvPolynomial σ K) (hD : D ≠ 0) (hD' : ∀ i v, m.degree (f i) v = 0 ∨ m.degree D v = 0)
    (g : MvPolynomial σ K) (hg : D * g ∈ Ideal.span (Set.range f)) : g ∈ Ideal.span (Set.range f) := by sorry

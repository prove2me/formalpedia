-- Prove2me | Theorems.hex_9b.hex_08.Thm_GlobalTheory_WeightOrderLemmas_fock_symm
-- name    : GlobalTheory.WeightOrderLemmas.fock_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:54.684588+00:00
-- url     : https://prove2.me/theorems/9b08ac6c-b171-5fde-806a-a9732129fe34
-- title:
--   Weight Order Lemmas: fock symm
-- statement:
--   The Weight Order Lemmas construction uses the fock symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L198-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L198-L209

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

theorem GlobalTheory.WeightOrderLemmas.fock_symm (f g : MvPolynomial σ K) : fock σ K f g = fock σ K g f := by sorry

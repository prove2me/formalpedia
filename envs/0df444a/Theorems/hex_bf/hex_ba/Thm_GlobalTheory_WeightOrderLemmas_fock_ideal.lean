-- Prove2me | Theorems.hex_bf.hex_ba.Thm_GlobalTheory_WeightOrderLemmas_fock_ideal
-- name    : GlobalTheory.WeightOrderLemmas.fock_ideal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:57.86515+00:00
-- url     : https://prove2.me/theorems/bfbaef19-3f66-511f-8c0e-ba3743849653
-- title:
--   Weight Order Lemmas: fock ideal
-- statement:
--   The Weight Order Lemmas construction uses the fock ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L356-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L356-L360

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
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] (x y : ι → κ → σ)
variable {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.fock_ideal {f h : MvPolynomial σ K} (hf : f ∈ Ideal.span (Set.range (qf x y K)))
    (hh : ∀ i, lp x y i h = 0) : fock σ K f h = 0 := by sorry

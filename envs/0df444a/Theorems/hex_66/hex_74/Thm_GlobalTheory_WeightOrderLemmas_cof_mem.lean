-- Prove2me | Theorems.hex_66.hex_74.Thm_GlobalTheory_WeightOrderLemmas_cof_mem
-- name    : GlobalTheory.WeightOrderLemmas.cof_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:28.135982+00:00
-- url     : https://prove2.me/theorems/66746a23-8077-5c3e-ac26-c594657daa5a
-- title:
--   Weight Order Lemmas: cof mem
-- statement:
--   The Weight Order Lemmas construction uses the cof mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L894-L896
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L894-L896

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
variable {K : Type} [Field K]
variable [DecidableEq Ix]
variable [Fintype Ix]

theorem GlobalTheory.WeightOrderLemmas.cof_mem [CharZero K] {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K} (hP : Deg Prod.fst a P)
    (hI : Inv P) : aeval (val h (gen K n)) P ∈ tensorLat K K fun t => dualWeyl K n n (mu h a t) := by sorry

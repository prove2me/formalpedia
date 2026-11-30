-- Prove2me | Theorems.hex_9c.hex_43.Thm_GlobalTheory_JointHarm_colOp_eq_smul_iff
-- name    : GlobalTheory.JointHarm.colOp_eq_smul_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:22:09.072076+00:00
-- url     : https://prove2.me/theorems/9c43e61a-fc38-5bab-a6de-5c65ef746924
-- title:
--   Joint Harm: col Op eq smul iff
-- statement:
--   The Joint Harm construction uses the col Op eq smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L319-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L319-L337

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.JointHarm

theorem GlobalTheory.JointHarm.colOp_eq_smul_iff {σ I J : Type*} [Fintype I] (z : I × J → σ) (k : J)
    (P : MvPolynomial σ ℂ) (c : ℂ) :
    colOp ℂ z k k P = c • P ↔ ∀ m ∈ P.support, ((∑ a, m (z (a, k)) : ℕ) : ℂ) = c := by sorry

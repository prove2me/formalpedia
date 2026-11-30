-- Prove2me | Theorems.hex_8a.hex_5c.Thm_GlobalTheory_JointHarm_colOp_monomial
-- name    : GlobalTheory.JointHarm.colOp_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:23:53.332001+00:00
-- url     : https://prove2.me/theorems/8a5cd1e6-3d68-512f-b0b2-865c6f1ff188
-- title:
--   Joint Harm: col Op monomial
-- statement:
--   The Joint Harm construction uses the col Op monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L280-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L280-L289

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

theorem GlobalTheory.JointHarm.colOp_monomial {σ I J : Type*} [Fintype I] (z : I × J → σ) (k : J) (m : σ →₀ ℕ) :
    colOp ℂ z k k (monomial m 1) = ((∑ a, (m (z (a, k)) : ℤ) : ℤ) : ℂ) • monomial m 1 := by sorry

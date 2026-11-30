-- Prove2me | Theorems.hex_4e.hex_d8.Thm_GlobalTheory_JointHarm_iSup_eigenspace_eq_top
-- name    : GlobalTheory.JointHarm.iSup_eigenspace_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:54.841329+00:00
-- url     : https://prove2.me/theorems/4ed802f3-fefa-5a1c-bfd8-fd86fea30295
-- title:
--   Joint Harm: i Sup eigenspace eq top
-- statement:
--   The Joint Harm construction uses the i Sup eigenspace eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L265-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L265-L278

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

theorem GlobalTheory.JointHarm.iSup_eigenspace_eq_top {σ ι : Type*} (g : ι → Module.End ℂ (MvPolynomial σ ℂ))
    (w : (σ →₀ ℕ) → ι → ℤ) (hg : ∀ m i, g i (monomial m 1) = (w m i : ℂ) • monomial m 1) :
    ⨆ κ : ι → ℤ, (⨅ i, Module.End.eigenspace (g i) (κ i : ℂ)) = ⊤ := by sorry

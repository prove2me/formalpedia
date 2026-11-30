-- Prove2me | Theorems.hex_61.hex_0f.Thm_GlobalTheory_JointHarm_exists_highest_pair
-- name    : GlobalTheory.JointHarm.exists_highest_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:54.722505+00:00
-- url     : https://prove2.me/theorems/610f64ed-0cd3-5762-aad5-6521bc8ea2b7
-- title:
--   Joint Harm: exists highest pair
-- statement:
--   The Joint Harm construction uses the exists highest pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L130-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean#L130-L263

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

theorem GlobalTheory.JointHarm.exists_highest_pair {V : Type*} [AddCommGroup V] [Module ℂ V] {k l : ℕ}
    (e : Fin k → Fin k → Module.End ℂ V) (f : Fin l → Fin l → Module.End ℂ V)
    (he : ∀ i j a b, e i j * e a b - e a b * e i j =
      (if j = a then e i b else 0) - (if b = i then e a j else 0))
    (hf : ∀ i j a b, f i j * f a b - f a b * f i j =
      (if j = a then f i b else 0) - (if b = i then f a j else 0))
    (hef : ∀ i j a b, Commute (e i j) (f a b))
    (hde : ⨆ κ : Fin k → ℤ, (⨅ i, Module.End.eigenspace (e i i) (κ i : ℂ)) = ⊤)
    (hdf : ⨆ κ : Fin l → ℤ, (⨅ i, Module.End.eigenspace (f i i) (κ i : ℂ)) = ⊤)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hWe : ∀ i j, ∀ w ∈ W, e i j w ∈ W)
    (hWf : ∀ i j, ∀ w ∈ W, f i j w ∈ W) (hW0 : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ (∀ i j, i < j → e i j v = 0) ∧ (∀ i j, i < j → f i j v = 0) ∧
      ∃ (κ : Fin k → ℤ) (κ' : Fin l → ℤ), (∀ i, e i i v = (κ i : ℂ) • v) ∧
        ∀ i, f i i v = (κ' i : ℂ) • v := by sorry

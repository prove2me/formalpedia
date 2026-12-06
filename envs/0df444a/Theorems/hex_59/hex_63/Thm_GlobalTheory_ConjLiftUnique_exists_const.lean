-- Prove2me | Theorems.hex_59.hex_63.Thm_GlobalTheory_ConjLiftUnique_exists_const
-- name    : GlobalTheory.ConjLiftUnique.exists_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:15:36.819097+00:00
-- url     : https://prove2.me/theorems/5963a6f9-9098-51d4-8030-7d493b9b1695
-- title:
--   Conj Lift Unique: exists const
-- statement:
--   The Conj Lift Unique construction uses the exists const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormEqMulInner.lean#L63-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormEqMulInner.lean#L63-L125

import Mathlib
import Definitions.hex_0b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqConstMulProdInnerOfSlotwise
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ConjLiftUnique
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.ConjLiftUnique.exists_const (B : (∀ i, E i) → W → (∀ i, E i) → W → ℂ) (w₀ : W) (h₀ : ‖w₀‖ = 1)
    (h1 : ∀ w w' i v v', ∃ c : ℂ, ∀ a a' : E i,
      B (Function.update v i a) w (Function.update v' i a') w' = c * ⟪a, a'⟫_ℂ)
    (h2 : ∀ v v', ∃ c : ℂ, ∀ w w', B v w v' w' = c * ⟪w, w'⟫_ℂ) :
    ∃ c : ℂ, ∀ v w v' w', B v w v' w' = c * ((∏ i, ⟪v i, v' i⟫_ℂ) * ⟪w, w'⟫_ℂ) := by sorry

-- Prove2me | Theorems.hex_64.hex_24.Thm_GlobalTheory_TensorHW_ker_bot
-- name    : GlobalTheory.TensorHW.ker_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:21.321741+00:00
-- url     : https://prove2.me/theorems/6424d587-8e54-51b7-ae19-c33ebb262e98
-- title:
--   Tensor HW: ker bot
-- statement:
--   The Tensor HW construction uses the ker bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L209-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L209-L245

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensorHW.ker_bot {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct act) {μ : Ix p q → ℚ}
    (hirr : ∀ W, KStable act W → W = ⊥ ∨ W = ⊤) (φ : V →ₗ[ℂ] ℂ) {v : V} (hφ : φ v ≠ 0)
    (h1 : ∀ a y, φ (act (Eab a a) y) = ((μ a : ℚ) : ℂ) * φ y)
    (h2 : ∀ a b, posC a b → ∀ y, φ (act (Eab b a) y) = 0) (N : Submodule ℂ V)
    (hN : N ≤ LinearMap.ker φ) (hN' : ∀ a b, posC a b → N ≤ N.comap (act (Eab a b))) : N = ⊥ := by sorry

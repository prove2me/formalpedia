-- Prove2me | Theorems.hex_af.hex_c0.Thm_GlobalTheory_TensorHW_ctrR_act
-- name    : GlobalTheory.TensorHW.ctrR_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:03:52.367396+00:00
-- url     : https://prove2.me/theorems/afc0ba68-669e-4183-93f3-5b559e3dde09
-- title:
--   Tensor HW: ctr R act
-- statement:
--   The Tensor HW construction uses the ctr R act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L294-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L294-L300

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
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

theorem GlobalTheory.TensorHW.ctrR_act (a₁ : Mat p q →ₗ[ℂ] Module.End ℂ V₁) (a₂ : Mat p q →ₗ[ℂ] Module.End ℂ V₂)
    (Z : Mat p q) (ψ : V₂ →ₗ[ℂ] ℂ) (u : TensorProduct ℂ V₁ V₂) :
    ctrR ψ (tensAct a₁ a₂ Z u) = a₁ Z (ctrR ψ u) + ctrR (ψ ∘ₗ a₂ Z) u := by sorry

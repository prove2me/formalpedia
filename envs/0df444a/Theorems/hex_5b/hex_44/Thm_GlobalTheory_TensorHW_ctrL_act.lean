-- Prove2me | Theorems.hex_5b.hex_44.Thm_GlobalTheory_TensorHW_ctrL_act
-- name    : GlobalTheory.TensorHW.ctrL_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:55:02.379129+00:00
-- url     : https://prove2.me/theorems/5b44eb21-3747-5cf4-81d0-fa3418267a93
-- title:
--   Tensor HW: ctr L act
-- statement:
--   The Tensor HW construction uses the ctr L act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L302-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L302-L309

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

theorem GlobalTheory.TensorHW.ctrL_act (a₁ : Mat p q →ₗ[ℂ] Module.End ℂ V₁) (a₂ : Mat p q →ₗ[ℂ] Module.End ℂ V₂)
    (Z : Mat p q) (φ : V₁ →ₗ[ℂ] ℂ) (s : ℂ) (hφ : ∀ y, φ (a₁ Z y) = s * φ y)
    (u : TensorProduct ℂ V₁ V₂) :
    ctrL φ (tensAct a₁ a₂ Z u) = s • ctrL φ u + a₂ Z (ctrL φ u) := by sorry

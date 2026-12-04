-- Prove2me | Theorems.hex_92.hex_30.Thm_UpperTheory_center_tensorProduct_le_sup_map_center
-- name    : UpperTheory.center_tensorProduct_le_sup_map_center
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:09:53.347518+00:00
-- url     : https://prove2.me/theorems/9230e57e-eb0e-568b-a71b-9f2db6bb9082
-- title:
--   Upper Theory: center tensor Product le sup map center
-- statement:
--   The Upper Theory construction uses the center tensor Product le sup map center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CenterTensorProductLeSupMapCenter.lean#L4-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CenterTensorProductLeSupMapCenter.lean#L4-L48

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Definitions.hex_00.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterTensorProductLeSupMapCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.center_tensorProduct_le_sup_map_center :
    ∀ (A B : Type) [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B], Subalgebra.center ℂ (TensorProduct ℂ A B) ≤ (Subalgebra.center ℂ A).map (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] TensorProduct ℂ A B) ⊔ (Subalgebra.center ℂ B).map (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] TensorProduct ℂ A B) := by sorry

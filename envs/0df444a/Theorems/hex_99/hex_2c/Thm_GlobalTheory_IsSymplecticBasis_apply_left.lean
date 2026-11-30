-- Prove2me | Theorems.hex_99.hex_2c.Thm_GlobalTheory_IsSymplecticBasis_apply_left
-- name    : GlobalTheory.IsSymplecticBasis.apply_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:31:05.974594+00:00
-- url     : https://prove2.me/theorems/992cec09-466c-41ee-b58c-9909c3fb25d9
-- title:
--   Is Symplectic Basis: apply left
-- statement:
--   The Is Symplectic Basis construction uses the apply left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/DualRestrictSurjectiveOfIsTorsionFreeQuotient.lean#L357-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/DualRestrictSurjectiveOfIsTorsionFreeQuotient.lean#L357-L359

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Function
open GlobalTheory
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}
open GlobalTheory.IsSymplecticBasis
variable {b : Basis (ι ⊕ ι) R M}

theorem GlobalTheory.IsSymplecticBasis.apply_left [Finite ι] (h : IsSymplecticBasis B b) (x : M) (k : ι) :
    B (b (Sum.inl k)) x = b.repr x (Sum.inr k) := by sorry

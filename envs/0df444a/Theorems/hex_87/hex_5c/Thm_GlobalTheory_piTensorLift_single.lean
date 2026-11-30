-- Prove2me | Theorems.hex_87.hex_5c.Thm_GlobalTheory_piTensorLift_single
-- name    : GlobalTheory.piTensorLift_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:13.106252+00:00
-- url     : https://prove2.me/theorems/875c7994-bf61-5c6a-a9ba-9e4c6fa8cd1e
-- title:
--   Global Theory: pi Tensor Lift single
-- statement:
--   The Global Theory construction uses the pi Tensor Lift single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PiTensorLiftCompSingle.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PiTensorLiftCompSingle.lean#L32-L33

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct PiTensorProduct
open GlobalTheory
noncomputable section
universe u v w
variable {A : Type u} [CommRing A] {σ : Type w} [Fintype σ] [DecidableEq σ] {X : σ → Type v}
  [∀ s, CommRing (X s)] [∀ s, Algebra A (X s)] {S : Type*} [CommRing S] [Algebra A S]

theorem GlobalTheory.piTensorLift_single (f : ∀ s, X s →ₐ[A] S) (s : σ) (x : X s) :
    piTensorLift f (singleAlgHom s x) = f s x := by sorry

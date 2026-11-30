-- Prove2me | Theorems.hex_ba.hex_49.Thm_GlobalTheory_isLocalRing_tensorProduct_of_finite_of_points
-- name    : GlobalTheory.isLocalRing_tensorProduct_of_finite_of_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T22:59:41.972166+00:00
-- url     : https://prove2.me/theorems/ba4900da-79b2-4e65-8d03-fee6917737c8
-- title:
--   Global Theory: is Local Ring tensor Product of finite of points
-- statement:
--   The Global Theory construction uses the is Local Ring tensor Product of finite of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsLocalRingTensorProductOfFiniteOfPoints.lean#L15-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsLocalRingTensorProductOfFiniteOfPoints.lean#L15-L65

import Mathlib
import Definitions.hex_55.hex_67.Def_ReciprocityTheory_DualLattices_FormalChartAtZero
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingTensorProductOfFiniteOfPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
open GlobalTheory

theorem GlobalTheory.isLocalRing_tensorProduct_of_finite_of_points :
  (∀ (O A A' : Type) [CommRing O] [CommRing A] [CommRing A'] [IsLocalRing O] [IsLocalRing A] [IsLocalRing A'] [Algebra O A] [Algebra O A']
    [Module.Finite O A] [Module.Finite O A'], (A →ₐ[O] O) → (A' →ₐ[O] O) → IsLocalRing (A ⊗[O] A')) := by sorry

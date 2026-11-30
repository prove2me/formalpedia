-- Prove2me | Theorems.hex_9c.hex_88.Thm_UpperTheory_exists_section_of_integral_surjective_algClosed
-- name    : UpperTheory.exists_section_of_integral_surjective_algClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:44.631892+00:00
-- url     : https://prove2.me/theorems/9c88b6a6-526d-5393-98e0-ef695d8f22a4
-- title:
--   Upper Theory: exists section of integral surjective alg Closed
-- statement:
--   The Upper Theory construction uses the exists section of integral surjective alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsSectionOfIntegralSurjectiveAlgClosed.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsSectionOfIntegralSurjectiveAlgClosed.lean#L5-L23

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_80.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionOfIntegralSurjectiveAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.exists_section_of_integral_surjective_algClosed :
    ∀ (K : Type) [Field K] [IsAlgClosed K] {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of K)) [IsIntegralHom g] [Surjective g], ∃ s : Spec (CommRingCat.of K) ⟶ Y, s ≫ g = 𝟙 _ := by sorry

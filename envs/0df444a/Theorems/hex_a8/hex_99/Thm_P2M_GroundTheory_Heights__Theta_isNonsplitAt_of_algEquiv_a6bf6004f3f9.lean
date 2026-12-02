-- Prove2me | Theorems.hex_a8.hex_99.Thm_P2M_GroundTheory_Heights__Theta_isNonsplitAt_of_algEquiv_a6bf6004f3f9
-- name    : P2M_GroundTheory_Heights__Theta_isNonsplitAt_of_algEquiv_a6bf6004f3f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:18:13.715772+00:00
-- url     : https://prove2.me/theorems/a8995ed7-8ff2-581c-b6da-e33b7bbc1d28
-- title:
--   P2 M Ground Theory Heights  Theta is Nonsplit At of alg Equiv a6bf6004f3f9: P2 M Ground Theory Heights  Theta is Nonsplit At of alg Equiv a6bf6004f3f9
-- statement:
--   The P2 M Ground Theory Heights  Theta is Nonsplit At of alg Equiv a6bf6004f3f9 construction uses the P2 M Ground Theory Heights  Theta is Nonsplit At of alg Equiv a6bf6004f3f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/RealPlace.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/RealPlace.lean#L127-L130

import Mathlib
import Definitions.hex_2b.hex_86.Def_GroundTheory_HeightsAndTheta_Theta_RealSignature
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Matrix GroundTheory.Automorphic NumberField NumberField.InfinitePlace.Completion TensorProduct
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {w : InfinitePlace K} (hw : w.IsReal)
omit [Algebra.IsQuadraticExtension K E]

theorem P2M_GroundTheory_Heights__Theta_isNonsplitAt_of_algEquiv_a6bf6004f3f9 {d : K} (ψ : E ≃ₐ[K] QuadraticAlgebra K d 0)
    (hd : ringEquivRealOfIsReal hw (algebraMap K w.Completion d) < 0) : IsNonsplitAt E w := by sorry

alias «GroundTheory».«Heights₂».«Theta».«isNonsplitAt_of_algEquiv» := P2M_GroundTheory_Heights__Theta_isNonsplitAt_of_algEquiv_a6bf6004f3f9

-- Prove2me | Theorems.hex_c9.hex_e6.Thm_UpperTheory_ConvolutionTheory_H_dcoShape
-- name    : UpperTheory.ConvolutionTheory.H.dcoShape
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:48:05.155085+00:00
-- url     : https://prove2.me/theorems/c9e6d111-ddf4-51e5-97cb-1bdfd5b3a72b
-- title:
--   H: dco Shape
-- statement:
--   The H construction uses the dco Shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DcoShape.lean#L51-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DcoShape.lean#L51-L101

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
open scoped Pointwise

theorem UpperTheory.ConvolutionTheory.H.dcoShape :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (a : Fin n → ℤ), Antitone a →
      (∀ g, g ∈ dco F a ↔ ∃ u ∈ unipotent F n ⊓ integralGL F n, ∃ y ∈ iwahori F n, g = u * torusPow F n a * y) ∧
      (∀ b, Antitone b → ∀ g ∈ dco F a, ∀ g' ∈ dco F b, g * g' ∈ dco F (a + b)) ∧
      uFn F a ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ ∧ BiI F (uFn F a) := by sorry

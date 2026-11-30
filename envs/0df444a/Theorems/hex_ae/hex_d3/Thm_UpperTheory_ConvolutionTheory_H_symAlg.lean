-- Prove2me | Theorems.hex_ae.hex_d3.Thm_UpperTheory_ConvolutionTheory_H_symAlg
-- name    : UpperTheory.ConvolutionTheory.H.symAlg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:48:27.826733+00:00
-- url     : https://prove2.me/theorems/aed39b0c-0ab8-5c34-a654-514f8d8cf21b
-- title:
--   H: sym Alg
-- statement:
--   The H construction uses the sym Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SymAlg.lean#L5-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SymAlg.lean#L5-L33

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_08.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.symAlg :
    ∀ (n l : ℕ) (y : LaurentRing n), symSum y ∈ symmetricLaurent n ∧ bc l (symSum y) = symSum (bc l y) ∧
      (∀ p ∈ symmetricLaurent n, symSum (y * p) = symSum y * p) ∧ (y ∈ symmetricLaurent n → bc l y ∈ symmetricLaurent n) ∧
      ∀ z : Fin n → ℂˣ, evalAt z (bc l y) = evalAt (z ^ l) y := by sorry

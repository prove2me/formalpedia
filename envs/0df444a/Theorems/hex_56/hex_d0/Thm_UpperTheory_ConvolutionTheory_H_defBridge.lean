-- Prove2me | Theorems.hex_56.hex_d0.Thm_UpperTheory_ConvolutionTheory_H_defBridge
-- name    : UpperTheory.ConvolutionTheory.H.defBridge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:48:31.424453+00:00
-- url     : https://prove2.me/theorems/56d02613-e3fa-5135-9dfa-dedd2f417689
-- title:
--   H: def Bridge
-- statement:
--   The H construction uses the def Bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DefBridge.lean#L48-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DefBridge.lean#L48-L84

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_ca.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DefBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.defBridge :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ),
      PositivityTheory.Rg.Tf.Loc.unitGL (n := Fin n) F = integralGL F n ∧
      PositivityTheory.Rg.Tf.Loc.iwahori (m := n) F = (iwahori F n : Set (GL (Fin n) F)) ∧
      (∃ ϖ : Fˣ, PositivityTheory.Rg.Tf.Loc.IsUniformiser (ϖ : F)) ∧
      ∀ ϖ : Fˣ, PositivityTheory.Rg.Tf.Loc.IsUniformiser (ϖ : F) → ∀ a : Fin n → ℤ,
        PositivityTheory.Rg.Tf.Loc.iwahoriFn F (PositivityTheory.Rg.Tf.Loc.diagPow ϖ a) = uFn F a := by sorry

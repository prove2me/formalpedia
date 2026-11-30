-- Prove2me | Theorems.hex_8b.hex_db.Thm_UpperTheory_ConvolutionTheory_H_constTerm
-- name    : UpperTheory.ConvolutionTheory.H.constTerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:48:28.002402+00:00
-- url     : https://prove2.me/theorems/8bdb2c98-9d02-5d05-a4a9-c85cd10a099b
-- title:
--   H: const Term
-- statement:
--   The H construction uses the const Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/ConstTerm.lean#L201-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/ConstTerm.lean#L201-L236

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_4e.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.constTerm :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (T : GL (Fin n) F → ℂ), T ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ → BiI F T →
      ∀ D : LaurentRing n, D ≠ 0 → (∀ z : Fin n → ℂˣ, evalAt z D ≠ 0 → ∀ f ∈ psI F z, ∫ g, T g * f g ∂μ = 0) →
      ∀ g₀ : GL (Fin n) F, ∫ g in {g | ∃ u ∈ unipotent F n, ∃ y ∈ iwahori F n, g = u * g₀ * y}, T g ∂μ = 0 := by sorry

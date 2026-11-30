-- Prove2me | Theorems.hex_8c.hex_8e.Thm_UpperTheory_ConvolutionTheory_L1_exists_transport
-- name    : UpperTheory.ConvolutionTheory.L1.exists_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:23.488155+00:00
-- url     : https://prove2.me/theorems/8c8eb148-0f38-51ae-9689-6cdc4af18292
-- title:
--   L1: exists transport
-- statement:
--   The L1 construction uses the exists transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphIso.lean#L144-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphIso.lean#L144-L176

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}

theorem UpperTheory.ConvolutionTheory.L1.exists_transport [MeasurableSpace (GL (Fin n) F')] [BorelSpace (GL (Fin n) F')]
    {m' : Measure (GL (Fin n) F')} [m'.IsHaarMeasure] (e : GL (Fin n) F ≃ₜ* GL (Fin n) F')
    (hK : ∀ g, e g ∈ integralGL F' n ↔ g ∈ integralGL F n)
    (hl : ∀ g, iwasawaExponent F' n (e g) = iwasawaExponent F n g) (hq : qF F' = qF F)
    (h1 : m' (integralGL F' n : Set (GL (Fin n) F')) = 1) (H' : SphericalHecke m' (F := F') (n := n)) :
    ∃ (_ : MeasurableSpace (GL (Fin n) F)) (_ : BorelSpace (GL (Fin n) F))
      (m : Measure (GL (Fin n) F)) (_ : m.IsHaarMeasure), m (integralGL F n : Set (GL (Fin n) F)) = 1 ∧
      ∃ H : SphericalHecke m (F := F) (n := n), (∀ x, (H : HeckeAlgebra m) x = (H' : HeckeAlgebra m') (e x)) ∧
        satakeTransform m H = satakeTransform m' H' := by sorry

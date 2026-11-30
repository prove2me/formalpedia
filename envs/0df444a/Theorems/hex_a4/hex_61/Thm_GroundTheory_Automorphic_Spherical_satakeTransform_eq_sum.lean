-- Prove2me | Theorems.hex_a4.hex_61.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_eq_sum
-- name    : GroundTheory.Automorphic.Spherical.satakeTransform_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:25:10.189526+00:00
-- url     : https://prove2.me/theorems/a4619057-de82-5c8b-b0e0-159270fddd86
-- title:
--   Spherical: satake Transform eq sum
-- statement:
--   The Spherical construction uses the satake Transform eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L229-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L229-L236

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.satakeTransform_eq_sum (h : SphericalHecke μ (F := F) (n := n)) :
    satakeTransform μ h = (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) •
      ∑ x ∈ cosetSupport h, single (iwasawaExponent F n x.out)
        (halfModulus F (iwasawaExponent F n x.out) * (h : HeckeAlgebra μ) x.out) := by sorry

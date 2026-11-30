-- Prove2me | Theorems.hex_97.hex_4d.Thm_GroundTheory_Automorphic_Spherical_sum_sphericalFun_gMat
-- name    : GroundTheory.Automorphic.Spherical.sum_sphericalFun_gMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:33:51.06881+00:00
-- url     : https://prove2.me/theorems/974d9148-5f94-583d-bd10-7bc745fdfdb9
-- title:
--   Spherical: sum spherical Fun g Mat
-- statement:
--   The Spherical construction uses the sum spherical Fun g Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L50-L61

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.sum_sphericalFun_gMat (z : Fin n → ℂˣ) (r : ℕ) (y : GL (Fin n) F) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ c : Pairs S → 𝓀[F],
        sphericalFun (paramChar F z) (y * gMat S c) =
      (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹ *
        evalAt z (satakeTransform μ (minusculeHecke μ r)) * sphericalFun (paramChar F z) y := by sorry

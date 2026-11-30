-- Prove2me | Theorems.hex_96.hex_17.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_right
-- name    : GroundTheory.Automorphic.Spherical.zonalSpherical_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:33:53.126731+00:00
-- url     : https://prove2.me/theorems/9617a460-3b29-5734-96db-392b34cc6381
-- title:
--   Spherical: zonal Spherical mul right
-- statement:
--   The Spherical construction uses the zonal Spherical mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L85-L88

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

theorem GroundTheory.Automorphic.Spherical.zonalSpherical_mul_right (z : Fin n → ℂˣ) (g : GL (Fin n) F) {k : GL (Fin n) F}
    (hk : k ∈ integralGL F n) : zonalSpherical μ z (g * k) = zonalSpherical μ z g := by sorry

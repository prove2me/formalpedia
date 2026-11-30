-- Prove2me | Theorems.hex_7c.hex_c4.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_one
-- name    : GroundTheory.Automorphic.Spherical.zonalSpherical_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:33:56.704397+00:00
-- url     : https://prove2.me/theorems/7cc41e24-d72a-5655-8092-28a905bc6ba5
-- title:
--   Spherical: zonal Spherical one
-- statement:
--   The Spherical construction uses the zonal Spherical one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L115-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L115-L132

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

theorem GroundTheory.Automorphic.Spherical.zonalSpherical_one (z : Fin n → ℂˣ) : zonalSpherical μ z 1 = 1 := by sorry

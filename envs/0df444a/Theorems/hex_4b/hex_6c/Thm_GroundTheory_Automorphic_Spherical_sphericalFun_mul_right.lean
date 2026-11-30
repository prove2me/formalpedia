-- Prove2me | Theorems.hex_4b.hex_6c.Thm_GroundTheory_Automorphic_Spherical_sphericalFun_mul_right
-- name    : GroundTheory.Automorphic.Spherical.sphericalFun_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:33:53.133279+00:00
-- url     : https://prove2.me/theorems/4b6c80a8-91bb-5f84-816f-58368883d8c1
-- title:
--   Spherical: spherical Fun mul right
-- statement:
--   The Spherical construction uses the spherical Fun mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L18-L22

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

theorem GroundTheory.Automorphic.Spherical.sphericalFun_mul_right {χ : levi F n (id : Fin n → Fin n) →* ℂ} (hχ : IsUnramified χ)
    (g : GL (Fin n) F) {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    sphericalFun χ (g * k) = sphericalFun χ g := by sorry

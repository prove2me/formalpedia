-- Prove2me | Theorems.hex_4c.hex_ec.Thm_GroundTheory_Automorphic_Spherical_sphericalFun_of_mem
-- name    : GroundTheory.Automorphic.Spherical.sphericalFun_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:33:52.758161+00:00
-- url     : https://prove2.me/theorems/4cec1311-866d-57a0-820d-6ca7e2c8a1bf
-- title:
--   Spherical: spherical Fun of mem
-- statement:
--   The Spherical construction uses the spherical Fun of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L24-L26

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

theorem GroundTheory.Automorphic.Spherical.sphericalFun_of_mem {χ : levi F n (id : Fin n → Fin n) →* ℂ} (hχ : IsUnramified χ)
    {k : GL (Fin n) F} (hk : k ∈ integralGL F n) : sphericalFun χ k = 1 := by sorry

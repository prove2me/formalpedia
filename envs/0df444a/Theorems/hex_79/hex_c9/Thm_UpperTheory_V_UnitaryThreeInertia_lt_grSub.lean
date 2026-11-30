-- Prove2me | Theorems.hex_79.hex_c9.Thm_UpperTheory_V_UnitaryThreeInertia_lt_grSub
-- name    : UpperTheory.V.UnitaryThreeInertia.lt_grSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:50.291165+00:00
-- url     : https://prove2.me/theorems/79c9fb9c-0d75-443d-b31d-377f0bb94a68
-- title:
--   Unitary Three Inertia: lt gr Sub
-- statement:
--   The Unitary Three Inertia construction uses the lt gr Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtGrSub.lean#L13-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtGrSub.lean#L13-L78

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_30.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtGrSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.lt_grSub :
    ∀ {O R : Type} [CommRing O] [CommRing R] [Algebra O R] [Finite R] (ℬ : ℤ → Submodule O R) [SetLike.GradedMonoid ℬ],
      ∃ S : Subgroup (GG 3 R), ∀ x, x ∈ S ↔ GrMat ℬ x.mat := by sorry

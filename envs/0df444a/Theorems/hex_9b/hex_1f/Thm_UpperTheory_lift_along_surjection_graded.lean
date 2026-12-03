-- Prove2me | Theorems.hex_9b.hex_1f.Thm_UpperTheory_lift_along_surjection_graded
-- name    : UpperTheory.lift_along_surjection_graded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:33:37.959887+00:00
-- url     : https://prove2.me/theorems/9b1f4e58-1094-5b4b-9c98-55635862b953
-- title:
--   Upper Theory: lift along surjection graded
-- statement:
--   The Upper Theory construction uses the lift along surjection graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LiftAlongSurjectionGraded.lean#L54-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LiftAlongSurjectionGraded.lean#L54-L105

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_36.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CondConj
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormEx
import Definitions.hex_10.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormUniq
import Definitions.hex_94.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapTor
import Definitions.hex_f9.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LiftAlongSurjectionGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.lift_along_surjection_graded :
    ∀ {O : Type} [CommRing O] [IsLocalRing O] {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ] [TopologicalSpace Γ] (F : Frame O G Γ ι), F.Ok → ∀ g₁, F.Marked g₁ → ∀ {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R'] (q : R →ₐ[O] R'), Function.Surjective q → ∀ (r : Γ →* GG 3 R) (r' : Γ →* GG 3 R'), F.Cond r → IsLocallyConstant (mats r) → push q r = r' → F.CondN g₁ r' →
     ∃ r₂ : Γ →* GG 3 R, F.IsPt g₁ r₂ ∧ push q r₂ = r' := by sorry

-- Prove2me | Theorems.hex_be.hex_91.Thm_UpperTheory_V_UnitaryThreeInertia_isPt_push
-- name    : UpperTheory.V.UnitaryThreeInertia.isPt_push
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:11.326844+00:00
-- url     : https://prove2.me/theorems/be91b12c-12c4-5cbe-81eb-ced10f9cff76
-- title:
--   Unitary Three Inertia: is Pt push
-- statement:
--   The Unitary Three Inertia construction uses the is Pt push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ConjPushMat.lean#L92-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ConjPushMat.lean#L92-L130

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_af.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjPushMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.isPt_push :
    ∀ {O : Type} [CommRing O] [IsLocalRing O] {G Γ ι : Type} [Group G] [Group Γ] [TopologicalSpace Γ] (F : Frame O G Γ ι) {R R' : Type} [CommRing R] [IsLocalRing R] [Algebra O R] [CommRing R'] [IsLocalRing R'] [Algebra O R'] (φ : R →ₐ[O] R') [IsLocalHom φ] (g₁ : Γ) (r : Γ →* GG 3 R), F.IsPt g₁ r → F.IsPt g₁ (push φ r) := by sorry

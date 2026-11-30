-- Prove2me | Theorems.hex_91.hex_f3.Thm_UpperTheory_V_UnitaryThreeInertia_exists_graded_lift_unitary_local_tame
-- name    : UpperTheory.V.UnitaryThreeInertia.exists_graded_lift_unitary_local_tame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:41:21.185695+00:00
-- url     : https://prove2.me/theorems/91f33093-970d-5db3-8871-c70af5ebccaf
-- title:
--   Unitary Three Inertia: exists graded lift unitary local tame
-- statement:
--   The Unitary Three Inertia construction uses the exists graded lift unitary local tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsGradedLiftUnitaryLocalTame.lean#L397-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsGradedLiftUnitaryLocalTame.lean#L397-L472

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_30.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtGrSub
import Definitions.hex_6a.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtUpper
import Definitions.hex_84.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtDiag
import Definitions.hex_e6.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtRedConj
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtBasis
import Definitions.hex_7a.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtCorr
import Definitions.hex_54.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtTorus
import Definitions.hex_45.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsGradedLiftUnitaryLocalTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.exists_graded_lift_unitary_local_tame :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.LocVan → ∀ {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R'] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜] (p : R →ₐ[O] R') (j : ℤ), Function.Surjective p → SmallExt O 𝒜 (RingHom.ker p) j →
    ∀ (v : ι), v = F.vl → ∀ (r' : F.D v →* GG 3 R'), Red (F.ηv v) (F.Ψv v) r' → F.LocAt v r' → IsLocallyConstant (mats r') →
      (∀ g, ∃ X, GrMat 𝒜 X ∧ X.map p = (r' g).mat) →
      ∃ r : F.D v →* GG 3 R, push p r = r' ∧ F.LocAt v r ∧ IsLocallyConstant (mats r) ∧ ∀ g, GrMat 𝒜 (r g).mat := by sorry

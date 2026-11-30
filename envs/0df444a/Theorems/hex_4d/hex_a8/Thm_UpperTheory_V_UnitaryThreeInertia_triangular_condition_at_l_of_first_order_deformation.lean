-- Prove2me | Theorems.hex_4d.hex_a8.Thm_UpperTheory_V_UnitaryThreeInertia_triangular_condition_at_l_of_first_order_deformation
-- name    : UpperTheory.V.UnitaryThreeInertia.triangular_condition_at_l_of_first_order_deformation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:29.92607+00:00
-- url     : https://prove2.me/theorems/4da8fbbc-830b-54ff-a1ca-f46528664512
-- title:
--   Unitary Three Inertia: triangular condition at l of first order deformation
-- statement:
--   The Unitary Three Inertia construction uses the triangular condition at l of first order deformation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TriangularConditionAtLOfFirstOrderDeformation.lean#L140-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TriangularConditionAtLOfFirstOrderDeformation.lean#L140-L169

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.triangular_condition_at_l_of_first_order_deformation :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.LocVan → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (f : R), (∀ x ∈ maximalIdeal R, x * f = 0) → f ∈ maximalIdeal R → ∀ (j : ℤ) (v : ι), v = F.vl →
      ∀ (r r₂ : F.D v →* GG 3 R) (z : F.D v → Gb (ResidueField O) j) (γ : F.D v → Matrix (Fin 3) (Fin 3) R), Red (F.ηv v) (F.Ψv v) r → F.LocAt v r →
      z ∈ F.ZL j v → (∀ g a b, ∃ o : O, residue O o = (z g).val a b ∧ γ g a b = o • f) → IsDeform r γ r₂ → F.LocAt v r₂ := by sorry

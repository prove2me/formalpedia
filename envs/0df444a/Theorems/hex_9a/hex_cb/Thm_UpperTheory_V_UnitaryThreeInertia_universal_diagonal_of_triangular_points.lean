-- Prove2me | Theorems.hex_9a.hex_cb.Thm_UpperTheory_V_UnitaryThreeInertia_universal_diagonal_of_triangular_points
-- name    : UpperTheory.V.UnitaryThreeInertia.universal_diagonal_of_triangular_points
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T00:44:48.365755+00:00
-- url     : https://prove2.me/theorems/9acbd5fc-33c0-571b-93a3-c6ede5ebc2d1
-- title:
--   Unitary Three Inertia: universal diagonal of triangular points
-- statement:
--   The Unitary Three Inertia construction uses the universal diagonal of triangular points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/UniversalDiagonalOfTriangularPoints.lean#L22-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/UniversalDiagonalOfTriangularPoints.lean#L22-L72

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_66.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinCrit
import Definitions.hex_06.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DiagEq
import Definitions.hex_2d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresEx
import Definitions.hex_2d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_UniversalDiagonalOfTriangularPoints
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia UpperTheory.V.Pr

theorem UpperTheory.V.UnitaryThreeInertia.universal_diagonal_of_triangular_points :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.Cl1 → ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    (∀ (A : Type) [CommRing A] [Algebra O A] [IsCD O A], (∀ a ∈ maximalIdeal O, algebraMap O A a = 0) → ∀ r : Γ →* GG 3 A, F.IsPt g₁ r → Upper F.η r ∨ Lower F.η r) →
      Module.Finite O (wpart O u 0) := by sorry

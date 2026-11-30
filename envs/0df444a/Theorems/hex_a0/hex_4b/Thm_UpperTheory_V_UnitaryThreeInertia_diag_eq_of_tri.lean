-- Prove2me | Theorems.hex_a0.hex_4b.Thm_UpperTheory_V_UnitaryThreeInertia_diag_eq_of_tri
-- name    : UpperTheory.V.UnitaryThreeInertia.diag_eq_of_tri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:30:08.072563+00:00
-- url     : https://prove2.me/theorems/a04b74ce-c779-5970-b80d-92b2b0762973
-- title:
--   Unitary Three Inertia: diag eq of tri
-- statement:
--   The Unitary Three Inertia construction uses the diag eq of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/DiagEq.lean#L277-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/DiagEq.lean#L277-L289

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_21.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MapDiagonalRepMatrixEq
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_06.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DiagEq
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

theorem UpperTheory.V.UnitaryThreeInertia.diag_eq_of_tri :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.Cl1 → ∀ g₁, F.Marked g₁ → ∀ {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] [IsLocalHom (algebraMap O A)] (r : Γ →* GG 3 A), F.IsPt g₁ r →
      Upper F.η r ∨ Lower F.η r → ∀ g a, (r g).mat a a = (F.rz A g).mat a a := by sorry

-- Prove2me | Theorems.hex_5a.hex_14.Thm_UpperTheory_V_UnitaryThreeInertia_exists_graded_basis
-- name    : UpperTheory.V.UnitaryThreeInertia.exists_graded_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:48.356134+00:00
-- url     : https://prove2.me/theorems/5a14df3e-fa62-5825-b513-eb9814e81b3d
-- title:
--   Unitary Three Inertia: exists graded basis
-- statement:
--   The Unitary Three Inertia construction uses the exists graded basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/UnivGr.lean#L99-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/UnivGr.lean#L99-L114

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_6f.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonEx
import Definitions.hex_d4.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonMap
import Definitions.hex_66.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonUniq
import Definitions.hex_57.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriCanon
import Definitions.hex_b6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_UnivGr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.exists_graded_basis :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    ∀ v ∈ F.Tb, ∃ h : GL (Fin 3) R, InHat h ∧ GrMat (wpart O u) h.val ∧ GrMat (wpart O u) (h⁻¹).val ∧
      (v = F.vl → TriIn (F.ηv v) (F.Ψv v) (F.Iv v) (u.comp (F.loc v)) h) ∧ (v ∈ F.Sb → DiagIn (F.ηv v) (F.Ψv v) (F.Iv v) (u.comp (F.loc v)) h) := by sorry

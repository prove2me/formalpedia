-- Prove2me | Theorems.hex_a4.hex_b5.Thm_UpperTheory_V_UnitaryThreeInertia_sring_eq_adjoin
-- name    : UpperTheory.V.UnitaryThreeInertia.sring_eq_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:11.329503+00:00
-- url     : https://prove2.me/theorems/a4b5dc65-06c9-5bcb-b796-2ac20f662bd1
-- title:
--   Unitary Three Inertia: sring eq adjoin
-- statement:
--   The Unitary Three Inertia construction uses the sring eq adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/Adjoin.lean#L297-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/Adjoin.lean#L297-L348

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_2d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresEx
import Definitions.hex_6a.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_Adjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.sring_eq_adjoin :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    Module.Finite O (wpart O u 0) → Sring O u = Algebra.adjoin O {x | ∃ g a b, F.η g = 1 ∧ x = (u g).mat a b} ∧ ∀ j, Module.Finite O (wpart O u j) := by sorry

-- Prove2me | Theorems.hex_d8.hex_39.Thm_UpperTheory_V_UnitaryThreeInertia_mprime_coord
-- name    : UpperTheory.V.UnitaryThreeInertia.mprime_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T20:31:45.291562+00:00
-- url     : https://prove2.me/theorems/d839250e-7221-57e9-b29a-14d6706396a2
-- title:
--   Unitary Three Inertia: mprime coord
-- statement:
--   The Unitary Three Inertia construction uses the mprime coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/PrecompleteOfPowLe.lean#L385-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/PrecompleteOfPowLe.lean#L385-L426

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_36.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CondConj
import Definitions.hex_21.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MapDiagonalRepMatrixEq
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_EntInMulRight
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_bb.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PrecompleteOfPowLe
import Definitions.hex_90.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_PrecompleteOfPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory.V.UnitaryThreeInertia.MP

theorem UpperTheory.V.UnitaryThreeInertia.mprime_coord :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    ∀ (W : WPres O ℤ R), F.Adapted u W → ∀ a : O, a ≠ 0 → ∃ d : F.ShaO a →+ (W.σ → O ⧸ Ideal.span {a}), Function.Injective d ∧
      (∀ x i, W.wt i ≠ -1 → d x i = 0) ∧ ∀ x f, W.π f = 0 → ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) f • d x i = 0 := by sorry

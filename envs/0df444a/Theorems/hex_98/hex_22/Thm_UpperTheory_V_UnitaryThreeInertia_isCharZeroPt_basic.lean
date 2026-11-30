-- Prove2me | Theorems.hex_98.hex_22.Thm_UpperTheory_V_UnitaryThreeInertia_isCharZeroPt_basic
-- name    : UpperTheory.V.UnitaryThreeInertia.isCharZeroPt_basic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:06.563503+00:00
-- url     : https://prove2.me/theorems/9822bc25-564b-548c-8a82-7ae5fe74c9ca
-- title:
--   Unitary Three Inertia: is Char Zero Pt basic
-- statement:
--   The Unitary Three Inertia construction uses the is Char Zero Pt basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CzBasic.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CzBasic.lean#L114-L127

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIsIntegral
import Definitions.hex_b0.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CzBasic
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.isCharZeroPt_basic :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [FaithfulSMul O (PadicAlgCl l)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ g₁, F.Marked g₁ → ∀ (r : Γ →* GG 3 (PadicAlgCl l)), F.IsCharZeroPt g₁ r → HasMult F.η r ∧ Normalised F.c g₁ r ∧ Continuous (mats r) ∧ ‖zeta F.c g₁ r - zeta F.c g₁ (F.rz (PadicAlgCl l))‖ < 1 ∧ ‖zeta F.c g₁ r‖ = 1 ∧
      (∀ g a, ‖(r g).mat a a - (F.rz (PadicAlgCl l) g).mat a a‖ < 1) ∧ ∀ t, F.IsCharZeroPt g₁ (conjBy (tor (PadicAlgCl l) t) r) := by sorry

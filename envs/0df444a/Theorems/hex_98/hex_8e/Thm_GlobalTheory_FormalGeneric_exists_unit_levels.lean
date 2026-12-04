-- Prove2me | Theorems.hex_98.hex_8e.Thm_GlobalTheory_FormalGeneric_exists_unit_levels
-- name    : GlobalTheory.FormalGeneric.exists_unit_levels
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:57.98701+00:00
-- url     : https://prove2.me/theorems/988e47d9-6c88-50a3-bba4-25592266ab99
-- title:
--   Formal Generic: exists unit levels
-- statement:
--   The Formal Generic construction uses the exists unit levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/GenericIsoAgreesOnCompletePoints.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/GenericIsoAgreesOnCompletePoints.lean#L77-L88

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
variable {B : Type} [CommRing B] (J : Ideal B)

theorem GlobalTheory.FormalGeneric.exists_unit_levels [IsAdicComplete J B] (v : ∀ e : ℕ, Γ(Spec (CommRingCat.of (B ⧸ J ^ (e + 1))), ⊤)ˣ)
    (h : ∀ e z, gm (adicLevelMap J (Nat.le_succ (e + 1))) z ⊤ (v (e + 1)) = gm (𝟙 _) z ⊤ (v e)) :
    ∃ V : Γ(Spec (CommRingCat.of B), ⊤)ˣ, ∀ (e : ℕ) (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of (B ⧸ J ^ (e + 1))))
      (z : Z), gm (q ≫ adicLevelι J (e + 1)) z ⊤ V = gm q z ⊤ (v e) := by sorry

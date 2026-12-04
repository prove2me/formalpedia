-- Prove2me | Theorems.hex_89.hex_07.Thm_GlobalTheory_BaseModelEx_card_stab_ne_zero
-- name    : GlobalTheory.BaseModelEx.card_stab_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:03:12.167393+00:00
-- url     : https://prove2.me/theorems/890746e7-30ef-5795-9cd5-5179d67a8105
-- title:
--   Base Model Ex: card stab ne zero
-- statement:
--   The Base Model Ex construction uses the card stab ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsBaseModelSemiAbelian.lean#L75-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsBaseModelSemiAbelian.lean#L75-L100

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodPullback
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsDominantPullbackFstOfFlatOfInjective
import Definitions.hex_a2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsActionModelOfExt
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoprimeLevelStatement
import Definitions.hex_ea.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelChangeExtendsBaseModelStatement
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleSurjectiveLevelMapStatement
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliLevelQuotientByFiniteGroupStatement
import Definitions.hex_45.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushforwardPolarisationBundleInvertibleOnModelStatement
import Definitions.hex_ac.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsQuotientModelByTameFiniteGroupStatement
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersionStatement
import Definitions.hex_83.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IterateEqIdOfTrivialOnFixedFibreStatement
import Definitions.hex_e3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteOrderAutomorphismFixingLevelTrivialOnFixedStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCompactModelAboveFullLevelStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBaseModelSemiAbelian
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseModelEx

theorem GlobalTheory.BaseModelEx.card_stab_ne_zero {X Y : Scheme.{0}} {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (x : Y ⟶ X) {n J : ℕ}
    (hn : n.Prime) (h : ∀ g, x ≫ (ρ g).hom = x → g ^ n ^ J = 1) {k : Type} [Field k] (hk : (n : k) ≠ 0) :
    (Nat.card {g // x ≫ (ρ g).hom = x} : k) ≠ 0 := by sorry

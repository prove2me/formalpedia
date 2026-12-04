-- Prove2me | Theorems.hex_68.hex_d6.Thm_GlobalTheory_Ex_ThetaDescent_exists_spread
-- name    : GlobalTheory.Ex.ThetaDescent.exists_spread
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:02:48.496793+00:00
-- url     : https://prove2.me/theorems/68d64003-c79a-570e-9b36-c029804eb633
-- title:
--   Theta Descent: exists spread
-- statement:
--   The Theta Descent construction uses the exists spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTateIsoOfLevel.lean#L199-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTateIsoOfLevel.lean#L199-L266

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaDescent

theorem GlobalTheory.Ex.ThetaDescent.exists_spread (hG : GlobalFnsSt) (hB : SecBaseChangeAnySt) {F K κ : Type} [Field F] [Field K] [IsAlgClosed K]
    [Field κ] {S : Scheme.{0}} (sF : S ⟶ Sp F) [LocallyOfFiniteType sF] (P : PolAV S) (b : F →+* K) (i : K →+* κ)
    (y : Sp κ ⟶ S) (hy : y ≫ sF = spMap (i.comp b)) {La : Type} [AddCommGroup La] [Module.Free ℤ La]
    [Module.Finite ℤ La] (m : ℕ) (hm : Odd m) (hu : IsUnit (m : Γ(S, ⊤))) (x : La → (Over.mk y ⟶ P.A))
    (hadd : ∀ a c, x (a + c) = x a * x c) (hpow : ∀ a, x a ^ m ^ 2 = 1) (v : La → K)
    (hv : IsThetaPt P m x fun a => fnOf (i (v a))) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (j : A →+* κ) (s : A →+* K) (k : K →+* A) (t : Sp A ⟶ S)
      (J : Over.mk y ⟶ Over.mk t) (xA : La → (Over.mk t ⟶ P.A)), Function.Injective j ∧ j.comp k = i ∧
      (∀ x, s (k x) = x) ∧ J.left = spMap j ∧ t ≫ sF = spMap (k.comp b) ∧ (∀ a, J ≫ xA a = x a) ∧
      IsThetaPt P m xA fun a => fnA (k (v a)) := by sorry

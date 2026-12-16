-- Prove2me | Theorems.hex_bb.hex_38.Thm_GlobalTheory_T_hodgeToOmega_canonical_extension_base_change
-- name    : GlobalTheory.T.hodgeToOmega_canonical_extension_base_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:01:40.665468+00:00
-- url     : https://prove2.me/theorems/bb38d0cc-8888-5bb6-9b0d-2a238180735e
-- title:
--   T: hodge To Omega canonical extension base change
-- statement:
--   The T construction uses the hodge To Omega canonical extension base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeToOmegaCanonicalExtensionBaseChangeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeToOmegaCanonicalExtensionBaseChangeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_b9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeToOmegaCanonicalExtensionBaseChange
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeToOmegaCanonicalExtensionBaseChangeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodgeToOmega_canonical_extension_base_change : ∀ (p : ℕ) [Fact p.Prime] (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (N : ℕ), (p : R) ^ N = 0 → ∀ (A : Over (Sp R)) [GrpObj A] (A' : Over (Sp R')) [GrpObj A'] (φ : A'.left ⟶ A.left) (h : IsGrpPullback A' A (spMap (algebraMap R R')) φ), IsAbelianScheme A → IsAbelianScheme A' → ∀ (G : PDivGroup p R) (G' : PDivGroup p R') (t : G.TorsionTower A) (t' : G'.TorsionTower A') (ψ : PrimitiveSubmodule A →ₗ[R] G.omega) (ψ' : PrimitiveSubmodule A' →ₗ[R'] G'.omega), (∀ c : PrimitiveSubmodule A, IsCan t c.1 (G.rigOfOmega (ψ c))) → (∀ c : PrimitiveSubmodule A', IsCan t' c.1 (G'.rigOfOmega (ψ' c))) → ∀ (c : PrimitiveSubmodule A) (hc : (GlobalTheory.Published.AbelianDeRham.bcMor h).pull c.1 ∈ PrimitiveSubmodule A'), ψ' ⟨_, hc⟩ = (t'.semiHom t (grpMor_of_isGrpPullback h)).omega (ψ c) := by sorry

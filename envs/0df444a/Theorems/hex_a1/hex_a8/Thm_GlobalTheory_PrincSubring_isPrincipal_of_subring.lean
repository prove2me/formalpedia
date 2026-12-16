-- Prove2me | Theorems.hex_a1.hex_a8.Thm_GlobalTheory_PrincSubring_isPrincipal_of_subring
-- name    : GlobalTheory.PrincSubring.isPrincipal_of_subring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:34:48.167137+00:00
-- url     : https://prove2.me/theorems/a1a8c4e4-d2c2-55ac-92bb-140d6ff3aaee
-- title:
--   Princ Subring: is Principal of subring
-- statement:
--   The Princ Subring construction uses the is Principal of subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrincipalOfSubring.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrincipalOfSubring.lean#L29-L52

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Definitions.hex_ac.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalSiegelOfGenericPrincipalSpecialAmple
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_f5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAlongIdIff
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConditionIffE8BundleKGroupTrivialStatement
import Definitions.hex_8c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerSymmetricAmpleStatement
import Definitions.hex_09.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KGroupTrivialSpreadsFromDvrGenericPointStatement
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KGroupTrivialDescendsFlatSurjectiveStatement
import Definitions.hex_b0.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherianSubringPrimeContractionOrDvrStatement
import Definitions.hex_ac.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConditionAlongBaseChangeOfPullbackStatement
import Definitions.hex_12.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalOfSubring
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.SiegelTypings
open GlobalTheory.PrincSubring
noncomputable section
open GlobalTheory GlobalTheory.PrincSubring

theorem GlobalTheory.PrincSubring.isPrincipal_of_subring : ∀ (h : ℕ) (R : Type) [CommRing R] (R₁ : Subring R) [IsNoetherianRing R₁] (A : Over (Sp R)) [GrpObj A] (P : LB (A ⊗ A).left) (A₁ : Over (Sp R₁)) [GrpObj A₁] (P₁ : LB (A₁ ⊗ A₁).left) (φ : A.left ⟶ A₁.left) (φ₂ : (A ⊗ A).left ⟶ (A₁ ⊗ A₁).left), IsSymmetricPair h A₁ P₁ → Out.RelAmple A₁ (diagPull A₁ P₁) → IsGrpPullback A A₁ (spMap R₁.subtype) φ → IsSquare φ φ₂ → LBIso P (P₁.pull φ₂) → IsPrincipal A P → IsPrincipal A₁ P₁ := by sorry

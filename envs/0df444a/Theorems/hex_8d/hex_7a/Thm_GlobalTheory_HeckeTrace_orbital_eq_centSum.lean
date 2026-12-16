-- Prove2me | Theorems.hex_8d.hex_7a.Thm_GlobalTheory_HeckeTrace_orbital_eq_centSum
-- name    : GlobalTheory.HeckeTrace.orbital_eq_centSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:11:22.939682+00:00
-- url     : https://prove2.me/theorems/8d7a6190-8f19-5c2f-95e2-7a5b84709d9f
-- title:
--   Hecke Trace: orbital eq cent Sum
-- statement:
--   The Hecke Trace construction uses the orbital eq cent Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceDefiniteFormEqSumConjClasses.lean#L189-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceDefiniteFormEqSumConjClasses.lean#L189-L200

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
import Definitions.hex_0e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldedEqOrbitalReps
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevelStatement
import Definitions.hex_96.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromPStatement
import Definitions.hex_4e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTestProductSupportFiniteLeftCosetsStatement
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairAdelicProdUnramifiedEmbeddingInjec
import Definitions.hex_39.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceDefiniteFormEqSumConjClasses
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_TwFin_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.HeckeTrace
variable {Γ G₁ G₂ : Type} [Group Γ] [Group G₁] [Group G₂]

theorem GlobalTheory.HeckeTrace.orbital_eq_centSum (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) (hι : Function.Injective (ι₁.prod ι₂))
    (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ) (γ : Γ) :
    ∑ᶠ q : DoubleCoset.Quotient ((Subgroup.centralizer {(ι₁.prod ι₂) γ} ⊓ (ι₁.prod ι₂).range : Subgroup (G₁ × G₂)) :
        Set (G₁ × G₂)) ((K₁.prod K₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)),
      (1 / (Nat.card (GlobalTheory.LKLoc.locPart (Subgroup.centralizer {(ι₁.prod ι₂) γ} ⊓ (ι₁.prod ι₂).range)
          (K₁.prod K₂) q.out) : ℂ)) *
        (fun h : G₁ × G₂ => f₁ h.1 * f₂ h.2) (q.out⁻¹ * (ι₁.prod ι₂) γ * q.out) =
      centSum ι₁ ι₂ (MonoidHom.id G₂) K₁ K₂ 1 f₁ f₂ γ := by sorry

-- Prove2me | Theorems.hex_9c.hex_b4.Thm_GlobalTheory_SecondChernDegreeSum_step_eq
-- name    : GlobalTheory.SecondChernDegreeSum.step_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:48:46.690055+00:00
-- url     : https://prove2.me/theorems/9cb4576b-6c20-5bf0-ba11-fee492e9e57e
-- title:
--   Second Chern Degree Sum: step eq
-- statement:
--   The Second Chern Degree Sum construction uses the step eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L168-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L168-L202

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.SecondChernDegreeSum
open Limits VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}

theorem GlobalTheory.SecondChernDegreeSum.step_eq {E E' E'' T : X.Modules} {N N' m : ℕ} {g : VMetric p E N} {g' : VMetric p E' N'}
    (G : g.IsCInf) (G' : g'.IsCInf) (w : E' ⟶ E) (w' : E'' ⟶ E)
    (hw : ∀ σ (U : X.Opens) (a b : Γ(E', U)), ∀ y ∈ ptsIn p σ U,
      (g.met σ).form (w.app U a) (w.app U b) y = (g'.met σ).form a b y)
    (hw' : ∀ σ (U : X.Opens) (a : Γ(E', U)) (t : Γ(E'', U)), ∀ y ∈ ptsIn p σ U,
      (g.met σ).form (w.app U a) (w'.app U t) y = 0)
    (fl : Vert.Flag E N) (fl' : Vert.Flag E' N') (i : Fin N) (j : Fin N') (hT : IsVB T m)
    (hm : (i : ℕ) = j + m) (u₁ : fl'.F j.castSucc ⟶ fl.F i.castSucc) (u₂ : fl'.F j.succ ⟶ fl.F i.succ)
    (v : T ⟶ fl.F i.castSucc) (τ : T ⟶ E'') (e₁ : u₁ ≫ fl.ι _ = fl'.ι _ ≫ w)
    (e₂ : u₂ ≫ fl.ι _ = fl'.ι _ ≫ w) (e₃ : v ≫ fl.ι _ = τ ≫ w') (i₁ : IsIso (biprod.desc u₁ v))
    (i₂ : IsIso (biprod.desc u₂ (v ≫ fl.step i))) :
    (grLB fl' j G').Isometric (grLB fl i G) ∧ ∀ σ,
      ((g.stepMet fl i).met σ).bcMeas (stepSeq_shortExact fl i) (fl.isVB i.castSucc) (fl.isVB_gr i) =
      ((g'.stepMet fl' j).met σ).bcMeas (stepSeq_shortExact fl' j) (fl'.isVB j.castSucc)
        (fl'.isVB_gr j) := by sorry

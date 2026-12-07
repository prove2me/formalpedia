-- Prove2me | Theorems.hex_4a.hex_66.Thm_GlobalTheory_RelAcyclicAmple_cechLB_exactAt_succ_of_fibres
-- name    : GlobalTheory.RelAcyclicAmple.cechLB_exactAt_succ_of_fibres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:25:39.465537+00:00
-- url     : https://prove2.me/theorems/4a66ae10-01a4-5445-961e-e59fa3215815
-- title:
--   Rel Acyclic Ample: cech LB exact At succ of fibres
-- statement:
--   The Rel Acyclic Ample construction uses the cech LB exact At succ of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleLineBundleRelativelyAcyclic.lean#L70-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleLineBundleRelativelyAcyclic.lean#L70-L95

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_aa.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubsingletonOfForallIsMaximalSmulEqZero
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclic
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open CategoryTheory.Limits
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RelAcyclicAmple
open GlobalTheory.AbLaw

theorem GlobalTheory.RelAcyclicAmple.cechLB_exactAt_succ_of_fibres (R : Type) [CommRing R] [IsNoetherianRing R] (Y : Scheme.{0})
    (f : Y ⟶ Spec (CommRingCat.of R)) [Flat f] (hproj : IsProjBy f) (F : LB Y) (hF : F.IsLB)
    (H : ∀ P : Ideal R, P.IsMaximal → ∃ (K : Type) (_ : Field K) (χ : R →+* K), RingHom.ker χ = P ∧
      ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → (pullback f (Spec.map (CommRingCat.ofHom χ))).Opens),
        (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → ∀ n : ℕ,
          (cechLB (pullback.snd f (Spec.map (CommRingCat.ofHom χ)))
            (F.pull (pullback.fst f (Spec.map (CommRingCat.ofHom χ)))) D).ExactAt (n + 1))
    (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Y.Opens) (hD : ∀ i, IsAffineOpen (D i))
    (hc : ⨆ i, D i = ⊤) (n : ℕ) : (cechLB f F D).ExactAt (n + 1) := by sorry

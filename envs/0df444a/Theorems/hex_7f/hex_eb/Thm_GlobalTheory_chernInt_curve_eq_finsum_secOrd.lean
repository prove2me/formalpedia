-- Prove2me | Theorems.hex_7f.hex_eb.Thm_GlobalTheory_chernInt_curve_eq_finsum_secOrd
-- name    : GlobalTheory.chernInt_curve_eq_finsum_secOrd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:51:07.359584+00:00
-- url     : https://prove2.me/theorems/7feb3dca-10da-5e73-923b-9ca64b3dcf57
-- title:
--   Global Theory: chern Int curve eq finsum sec Ord
-- statement:
--   The Global Theory construction uses the chern Int curve eq finsum sec Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernIntegralEqOrderSum.lean#L69-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernIntegralEqOrderSum.lean#L69-L124

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOrderFactorisationStatement
import Definitions.hex_1c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicSectionLocalOrderStatement
import Definitions.hex_1b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsOffOpenFinite
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurve
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_95.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOrderSum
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open ChernMass

theorem GlobalTheory.chernInt_curve_eq_finsum_secOrd : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k)
    [IsIntegral X], IsArithVar p 1 → ∀ σ : k →+* ℂ, Nonempty (AnRead p σ 1) → ∀ (L : LB X)
    (φ : Weight p σ L), φ.IsCInf → ∀ s : L.Sec, genericPoint X ∈ nonzeroLocus s →
    φ.chernInt 1 Set.univ (fun _ => 1) = ∑ᶠ y : CxPts p σ, (secOrd φ.isLB s y.pt : ℝ) := by sorry

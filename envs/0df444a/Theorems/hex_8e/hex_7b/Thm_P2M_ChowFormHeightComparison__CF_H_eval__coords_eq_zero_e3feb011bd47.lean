-- Prove2me | Theorems.hex_8e.hex_7b.Thm_P2M_ChowFormHeightComparison__CF_H_eval__coords_eq_zero_e3feb011bd47
-- name    : P2M_ChowFormHeightComparison__CF_H_eval__coords_eq_zero_e3feb011bd47
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:48:42.383641+00:00
-- url     : https://prove2.me/theorems/8e7b68a6-a8aa-5110-8c11-204376e6263e
-- title:
--   P2 M Chow Form Height Comparison  CF H eval  coords eq zero e3feb011bd47: P2 M Chow Form Height Comparison  CF H eval  coords eq zero e3feb011bd47
-- statement:
--   The P2 M Chow Form Height Comparison  CF H eval  coords eq zero e3feb011bd47 construction uses the P2 M Chow Form Height Comparison  CF H eval  coords eq zero e3feb011bd47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/StCharts.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/StCharts.lean#L17-L48

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinateNearGenericPoint
import Definitions.hex_1c.hex_8b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_StCharts
import Theorems.hex_56.hex_6a.Thm_P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.H
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}

theorem P2M_ChowFormHeightComparison__CF_H_eval__coords_eq_zero_e3feb011bd47 (hB : B.IsLB) {σ : R →+* ℂ} (y : CxPts p σ) {q : MvPolynomial (Fin m) R}
    (hq : q ∈ ptIdeal p s (under y)) : eval₂ σ (coords p σ hB s y) q = 0 := by sorry

alias «ChowFormHeightComparison₂».«CF».«H».«eval₂_coords_eq_zero» := P2M_ChowFormHeightComparison__CF_H_eval__coords_eq_zero_e3feb011bd47

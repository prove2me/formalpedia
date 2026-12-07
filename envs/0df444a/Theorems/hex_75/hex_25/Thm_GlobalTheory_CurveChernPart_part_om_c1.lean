-- Prove2me | Theorems.hex_75.hex_25.Thm_GlobalTheory_CurveChernPart_part_om_c1
-- name    : GlobalTheory.CurveChernPart.part_om_c1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:25:55.988951+00:00
-- url     : https://prove2.me/theorems/7525cd15-72cd-5cfc-b5f6-51186873eab1
-- title:
--   Curve Chern Part: part om c1
-- statement:
--   The Curve Chern Part construction uses the part om c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveChernPartOmC1.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveChernPartOmC1.lean#L36-L55

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveChernPartOmC1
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
open CategoryTheory AlgebraicGeometry MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.CurveChernPart

theorem GlobalTheory.CurveChernPart.part_om_c1 : ∀ (B : BottChern) (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k)
    (h : IsRegVar p 1) (R : ArRing B h) (N : HermLB p) (σ : k →+* ℂ) (ε : ℤˣ),
    (h.atlas σ).part (h.coeFld (R.om (R.c1 N)) σ) ε = (N.φ σ).chernPart 1 ε := by sorry

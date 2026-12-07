-- Prove2me | Theorems.hex_a0.hex_10.Thm_GlobalTheory_TorsionForm_isL2Met_of_isL2On
-- name    : GlobalTheory.TorsionForm.isL2Met_of_isL2On
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:24:36.847268+00:00
-- url     : https://prove2.me/theorems/a010be5d-5445-57a5-8382-a538740c3da4
-- title:
--   Torsion Form: is L2 Met of is L2 On
-- statement:
--   The Torsion Form construction uses the is L2 Met of is L2 On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsL2MetOfIsL2OnUnifChart.lean#L24-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsL2MetOfIsL2OnUnifChart.lean#L24-L63

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_d0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsL2MetOfIsL2OnUnifChart
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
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
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.Points
open GlobalTheory.LB (toMod)
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt per)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Real
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.isL2Met_of_isL2On (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (σ : k →+* ℂ)
    (A : Over S) (g D : ℕ) (L : HermLB (A.hom ≫ p)) (M : HermLB p)
    (ψ : toMod M.B ≅ (Scheme.Modules.pushforward A.hom).obj (toMod L.B)) (c : AlgChart p σ D)
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ)
    (hu : IsUnifChart c τ ex) (H : IsL2OnDiagonal L M ψ c τ ex) : IsL2Metric L (.ofLB M) ψ c τ ex := by sorry

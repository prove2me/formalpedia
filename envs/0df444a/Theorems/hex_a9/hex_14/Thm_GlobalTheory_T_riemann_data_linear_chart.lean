-- Prove2me | Theorems.hex_a9.hex_14.Thm_GlobalTheory_T_riemann_data_linear_chart
-- name    : GlobalTheory.T.riemann_data_linear_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:27:49.136483+00:00
-- url     : https://prove2.me/theorems/a914001d-b8e5-56a2-9302-aba424f24f4e
-- title:
--   T: riemann data linear chart
-- statement:
--   The T construction uses the riemann data linear chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataLinearChartStatement.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataLinearChartStatement.lean#L17-L29

import Mathlib
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataLinearChart
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataLinearChartStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Real CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.riemann_data_linear_chart : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (P : PPAS S)
    (h : VMetric p (omega P.A) P.g), P.IsDualRiemann (1 / 2) h → ∀ (σ : k →+* ℂ) (s : CxPts p σ)
    (τ₀ : Matrix (Fin P.g) (Fin P.g) ℂ) (e : (Fin P.g → ℂ) → CxPts (P.A.hom ≫ p) σ),
    τ₀.IsSymm → (τ₀.map Complex.im).PosDef →
    (∀ d : P.RiemannData s.1, ∃ F : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P.g → ℂ),
      (∀ z, (d.u.ex (F z)).left ≫ d.φ = (e z).1) ∧
      ∀ z w, HermFrame.form d.H (F z) (F w) = GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.herm τ₀ z w) →
    ∀ (U : S.Opens) (W : P.A.left.Opens) (hU : U ≤ unitSec P.A ⁻¹ᵁ W) (f f' : Γ(P.A.left, W)),
      s ∈ ptsIn p σ U → (h.met σ).form (dUnit P.A hU f) (dUnit P.A hU f') s =
        HermFrame.form ((2 : ℂ) • τ₀.map fun t => (t.im : ℂ))
          (fun a => fderiv ℂ (fun z => ev (P.A.hom ≫ p) σ W f (e z)) 0 (Pi.single a 1))
          (fun a => fderiv ℂ (fun z => ev (P.A.hom ≫ p) σ W f' (e z)) 0 (Pi.single a 1)) := by sorry

-- Prove2me | Theorems.hex_8c.hex_56.Thm_GlobalTheory_LocForm_locForm
-- name    : GlobalTheory.LocForm.locForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:45:46.22406+00:00
-- url     : https://prove2.me/theorems/8c56eb6c-1221-5767-b3ab-925a644d86c2
-- title:
--   Loc Form: loc Form
-- statement:
--   The Loc Form construction uses the loc Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSectionOrderFactorisation.lean#L133-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSectionOrderFactorisation.lean#L133-L186

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_f0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealGeneratedByPolyStatement
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_52.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOrderFactorisation
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ChartGlue
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.LocForm
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}

theorem GlobalTheory.LocForm.locForm : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k), IsArithVar p 1 →
    ∀ (σ : k →+* ℂ) (c : AlgChart p σ 1) (W : X.Opens) (f : Γ(X, W)), f ≠ 0 →
    ∀ (y : CxPts p σ), y ∈ c.e.source → ∀ hW : y.pt ∈ W, ∃ u : ReciprocityTheory.L2DbarEstimates.V 1 → ℂ,
      (∀ᶠ v in 𝓝 (c.e y), DifferentiableAt ℂ u v) ∧ u (c.e y) ≠ 0 ∧
      ∀ᶠ v in 𝓝 (c.e y), ev p σ W f (c.e.symm v) = u v * (v 0 - c.e y 0) ^ germOrd f hW := by sorry

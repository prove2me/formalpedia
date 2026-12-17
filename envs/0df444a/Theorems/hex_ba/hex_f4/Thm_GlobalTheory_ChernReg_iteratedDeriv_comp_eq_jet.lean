-- Prove2me | Theorems.hex_ba.hex_f4.Thm_GlobalTheory_ChernReg_iteratedDeriv_comp_eq_jet
-- name    : GlobalTheory.ChernReg.iteratedDeriv_comp_eq_jet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:07.016866+00:00
-- url     : https://prove2.me/theorems/baf46e7b-e7da-58c1-ab13-06b8dd093c09
-- title:
--   Chern Reg: iterated Deriv comp eq jet
-- statement:
--   The Chern Reg construction uses the iterated Deriv comp eq jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IteratedDerivCompEqJet.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IteratedDerivCompEqJet.lean#L17-L24

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricSmoothBiholomorphicTransferStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetricStatement
import Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricJetTransferBiholomorphicStatement
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChristoffelTransferBiholomorphicStatement
import Definitions.hex_90.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphicStatement
import Definitions.hex_00.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivCompEqJet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff

theorem GlobalTheory.ChernReg.iteratedDeriv_comp_eq_jet : ∀ (d : ℕ) (U U' : Set (ReciprocityTheory.L2DbarEstimates.V d)) (τ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (b b' : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ), IsOpen U → IsOpen U' → DifferentiableOn ℂ τ U → Set.MapsTo τ U U' → (∀ k l, ContDiffOn ℝ ∞ (fun v => b' v k l) U') → (∀ v ∈ U, IsUnit (b v).det) → (∀ v ∈ U', IsUnit (b' v).det) → (∀ v ∈ U, ∀ ξ ζ : ReciprocityTheory.L2DbarEstimates.V d, (ξ.ofLp ᵥ* b v) ⬝ᵥ star ζ.ofLp = ((fderiv ℂ τ v ξ).ofLp ᵥ* b' (τ v)) ⬝ᵥ star (fderiv ℂ τ v ζ).ofLp) → ∀ z ∈ U, ∀ (ξ : ReciprocityTheory.L2DbarEstimates.V d) (u : ℝ → ReciprocityTheory.L2DbarEstimates.V d), ContDiffAt ℝ ∞ u 0 → (∀ n, iteratedDeriv n u 0 = jet b n (z, ξ)) → ∀ n, iteratedDeriv n (τ ∘ u) 0 = jet b' n (τ z, fderiv ℂ τ z ξ) := by sorry

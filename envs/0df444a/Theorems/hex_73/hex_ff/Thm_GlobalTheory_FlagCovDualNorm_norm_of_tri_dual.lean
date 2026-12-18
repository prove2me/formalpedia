-- Prove2me | Theorems.hex_73.hex_ff.Thm_GlobalTheory_FlagCovDualNorm_norm_of_tri_dual
-- name    : GlobalTheory.FlagCovDualNorm.norm_of_tri_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:05.749554+00:00
-- url     : https://prove2.me/theorems/73ff5806-e242-5ec8-b337-6ff9813b05f6
-- title:
--   Flag Cov Dual Norm: norm of tri dual
-- statement:
--   The Flag Cov Dual Norm construction uses the norm of tri dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieGenericEigenMetricBound.lean#L76-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieGenericEigenMetricBound.lean#L76-L130

import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleGenericFibreData
import Definitions.hex_5b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetQuotGramRe
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_46.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRev
import Definitions.hex_42.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricBound
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCovDualNorm
open GlobalTheory.FlagCovDivCore GlobalTheory.GradedNorm
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
  {R K : Type} [CommRing R] [Field K]

theorem GlobalTheory.FlagCovDualNorm.norm_of_tri_dual {ψ : R →+* K} (hψ : Function.Injective ψ) {φ : c.F →+* R} {x : Sp R ⟶ Z.X} {φ' : c.F →+* K}
    {x' : Sp K ⟶ Z.X} {f : EigFrame Z φ x} {v : EigFrame Z φ' x'} {t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Kˣ}
    (hf : f.Tri ψ v t) {τ : E →+* ℂ} {m : ℕ} (hr : m = Dw.mult τ) {u : Fin m → (Sp (DualNumber R) ⟶ Z.t.G.left)}
    (hu : IsEigBasis Z φ x τ u) {A : Matrix (Fin m) (Fin m) R} (hA : IsUnit A.det) (ρ : Fin m → Kˣ)
    (h : ∀ (i : Fin m) (k : Fin (Dw.mult τ)) (d : Fin m → K),
      IsCombAtG Z.t x' (fun b => spMap (dualMap ψ) ≫ u b) d (v.v τ k) →
        ((k : ℕ) + i + 1 < m → ∑ b, ψ (A b i) * d b = 0) ∧
        ((k : ℕ) + i + 1 = m → ∑ b, ψ (A b i) * d b = ((ρ i)⁻¹ : Kˣ)))
    {σ : c.F →+* ℂ} (G : EigMet Z σ) {y : CxPts (genStr Z) σ} {g : EigFrame Z σ (y.1 ≫ genι Z)} {χ : R →+* ℂ}
    (hg : f.Tri χ g 1) (i : Fin m) :
    ∃ (k : EigFrame Z σ (y.1 ≫ genι Z)) (a : R), (∀ b, k.v τ (Fin.cast hr b) = spMap (dualMap χ) ≫ u b) ∧ IsUnit a ∧
      ψ a * t τ (Fin.cast hr i.rev) = ((ρ i)⁻¹ : Kˣ) ∧
      grSq (HermFrame.chg (A.map χ) ((G.gram y k τ)⁻¹.submatrix (Fin.cast hr) (Fin.cast hr))) i =
        ‖χ a‖ ^ 2 * (grSq (G.gram y g τ) (Fin.cast hr i.rev))⁻¹ := by sorry

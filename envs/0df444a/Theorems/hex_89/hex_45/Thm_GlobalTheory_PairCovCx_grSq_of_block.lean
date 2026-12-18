-- Prove2me | Theorems.hex_89.hex_45.Thm_GlobalTheory_PairCovCx_grSq_of_block
-- name    : GlobalTheory.PairCovCx.grSq_of_block
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:45:22.510484+00:00
-- url     : https://prove2.me/theorems/89458716-377c-54ed-8a77-4e9c014de12c
-- title:
--   Pair Cov Cx: gr Sq of block
-- statement:
--   The Pair Cov Cx construction uses the gr Sq of block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeMetric.lean#L125-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeMetric.lean#L125-L181

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricSetup
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormula
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionValueCompatible
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_ec.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeMetric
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
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovCx
open GlobalTheory.GradedNorm GlobalTheory.FlagCovDivCore GlobalTheory.FlagCovWeight Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}

theorem GlobalTheory.PairCovCx.grSq_of_block {R K : Type} [CommRing R] [Field K] {ψ : R →+* K} (hψ : Function.Injective ψ) {φ : c.F →+* R}
    {x : Sp R ⟶ Z.X} {φ' : c.F →+* K} {x' : Sp K ⟶ Z.X} {f : EigFrame Z φ x} {v : EigFrame Z φ' x'}
    {t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Kˣ} (hf : f.Tri ψ v t) {τ : E →+* ℂ}
    {u : Fin (Dw.mult τ) → (Sp (DualNumber R) ⟶ Z.t.G.left)} (hu : IsEigBasis Z φ x τ u)
    {A : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R} (hA : IsUnit A.det) (ρ : Kˣ) (i : Fin (Dw.mult τ))
    (h : ∀ a : Fin (Dw.mult τ) → R, ((a = fun b => A b i) ∨ ∃ k < i, a = fun b => A b i + A b k) →
      ∃ (w : Sp (DualNumber K) ⟶ Z.t.G.left) (cf : Fin (Dw.mult τ) → K),
      IsCombAtG Z.t x' (fun b => spMap (dualMap ψ) ≫ u b) (fun b => ψ (a b)) w ∧ IsCombAtG Z.t x' (v.v τ) cf w ∧
        cf i = (ρ⁻¹ : Kˣ) ∧ ∀ k, i < k → cf k = 0)
    {σ : c.F →+* ℂ} (Gm : EigMet Z σ) {yc : CxPts (genStr Z) σ} {g : EigFrame Z σ (yc.1 ≫ genι Z)} {χ : R →+* ℂ}
    (hg : f.Tri χ g 1) {M : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ}
    (hM : ∀ g' : EigFrame Z σ (yc.1 ≫ genι Z), (∀ i, g'.v τ i = spMap (dualMap χ) ≫ u i) →
      M = (Gm.gram yc g' τ)ᵀ) :
    ∃ a : R, IsUnit a ∧ ψ a = t τ i * (ρ⁻¹ : Kˣ) ∧
      grSq (HermFrame.chg (A.map χ) M) i = ‖χ a‖ ^ 2 * grSq (Gm.gram yc g τ) i := by sorry

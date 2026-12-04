-- Prove2me | Theorems.hex_da.hex_aa.Thm_P2M_ChowFormHeightComparison__CF_C_coneHom_eq_4df464488f3d
-- name    : P2M_ChowFormHeightComparison__CF_C_coneHom_eq_4df464488f3d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:15:39.421184+00:00
-- url     : https://prove2.me/theorems/daaa08e7-ab6e-50b1-b028-c0099f988e91
-- title:
--   P2 M Chow Form Height Comparison  CF C cone Hom eq 4df464488f3d: P2 M Chow Form Height Comparison  CF C cone Hom eq 4df464488f3d
-- statement:
--   The P2 M Chow Form Height Comparison  CF C cone Hom eq 4df464488f3d construction uses the P2 M Chow Form Height Comparison  CF C cone Hom eq 4df464488f3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L152-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L152-L161

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m : ℕ}
variable {Z : Scheme.{0}} {B : LB Z} {p : Z ⟶ Sp R} {s : Fin m → B.Sec} {σ : R →+* ℂ}
variable {y y' : CxPts p σ} {i j : B.ι}
variable [IsIntegral Z]
omit [IsIntegral Z]

theorem P2M_ChowFormHeightComparison__CF_C_coneHom_eq_4df464488f3d (z : Z) (h : z ∈ B.U i) (q : MvPolynomial (Fin m) R) :
    coneHom p s z i h q = Polynomial.map (Z.evaluation (B.U i) z h).hom
      (eval₂ (Polynomial.C.comp (algX p (B.U i))) (fun k => Polynomial.X * Polynomial.C ((s k).f i)) q) := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«coneHom_eq» := P2M_ChowFormHeightComparison__CF_C_coneHom_eq_4df464488f3d

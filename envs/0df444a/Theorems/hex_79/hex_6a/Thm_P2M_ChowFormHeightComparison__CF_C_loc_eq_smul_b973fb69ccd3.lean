-- Prove2me | Theorems.hex_79.hex_6a.Thm_P2M_ChowFormHeightComparison__CF_C_loc_eq_smul_b973fb69ccd3
-- name    : P2M_ChowFormHeightComparison__CF_C_loc_eq_smul_b973fb69ccd3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:15:55.513308+00:00
-- url     : https://prove2.me/theorems/796ac20a-babe-59f4-ac2f-592db380a42f
-- title:
--   P2 M Chow Form Height Comparison  CF C loc eq smul b973fb69ccd3: P2 M Chow Form Height Comparison  CF C loc eq smul b973fb69ccd3
-- statement:
--   The P2 M Chow Form Height Comparison  CF C loc eq smul b973fb69ccd3 construction uses the P2 M Chow Form Height Comparison  CF C loc eq smul b973fb69ccd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L77-L85

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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

theorem P2M_ChowFormHeightComparison__CF_C_loc_eq_smul_b973fb69ccd3 (hi : y ∈ ptsIn p σ (B.U i)) (hj : y ∈ ptsIn p σ (B.U j)) :
    ∃ c : ℂ, c ≠ 0 ∧ loc p s σ i y = c • loc p s σ j y := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«loc_eq_smul» := P2M_ChowFormHeightComparison__CF_C_loc_eq_smul_b973fb69ccd3

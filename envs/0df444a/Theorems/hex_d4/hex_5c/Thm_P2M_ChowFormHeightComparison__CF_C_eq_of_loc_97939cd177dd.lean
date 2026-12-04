-- Prove2me | Theorems.hex_d4.hex_5c.Thm_P2M_ChowFormHeightComparison__CF_C_eq_of_loc_97939cd177dd
-- name    : P2M_ChowFormHeightComparison__CF_C_eq_of_loc_97939cd177dd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:28:24.963034+00:00
-- url     : https://prove2.me/theorems/d45c3d6e-ec38-5695-bd2d-8a07ebc78138
-- title:
--   P2 M Chow Form Height Comparison  CF C eq of loc 97939cd177dd: P2 M Chow Form Height Comparison  CF C eq of loc 97939cd177dd
-- statement:
--   The P2 M Chow Form Height Comparison  CF C eq of loc 97939cd177dd construction uses the P2 M Chow Form Height Comparison  CF C eq of loc 97939cd177dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L107-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L107-L138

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

theorem P2M_ChowFormHeightComparison__CF_C_eq_of_loc_97939cd177dd (hE : Emb p s) (hi : y ∈ ptsIn p σ (B.U i)) (hj : y' ∈ ptsIn p σ (B.U j)) {c c' : ℂ}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (h : c • loc p s σ i y = c' • loc p s σ j y') : y = y' := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«eq_of_loc» := P2M_ChowFormHeightComparison__CF_C_eq_of_loc_97939cd177dd

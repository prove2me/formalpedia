-- Prove2me | Theorems.hex_c7.hex_c1.Thm_P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_iff_637d5f7c08ec
-- name    : P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_iff_637d5f7c08ec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:16:37.688985+00:00
-- url     : https://prove2.me/theorems/c7c19a77-f92e-550d-bf00-c75221b3cd7a
-- title:
--   P2 M Chow Form Height Comparison  CF C loc ne zero iff 637d5f7c08ec: P2 M Chow Form Height Comparison  CF C loc ne zero iff 637d5f7c08ec
-- statement:
--   The P2 M Chow Form Height Comparison  CF C loc ne zero iff 637d5f7c08ec construction uses the P2 M Chow Form Height Comparison  CF C loc ne zero iff 637d5f7c08ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L87-L88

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

theorem P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_iff_637d5f7c08ec (hi : y ∈ ptsIn p σ (B.U i)) (k : Fin m) :
    loc p s σ i y k ≠ 0 ↔ y ∈ ptsIn p σ (nonzeroLocus (s k)) := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«loc_ne_zero_iff» := P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_iff_637d5f7c08ec

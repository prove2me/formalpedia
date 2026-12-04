-- Prove2me | Theorems.hex_59.hex_23.Thm_P2M_ChowFormHeightComparison__CF_C_evaluation_resG_7b4232c83629
-- name    : P2M_ChowFormHeightComparison__CF_C_evaluation_resG_7b4232c83629
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:13.078533+00:00
-- url     : https://prove2.me/theorems/5923b016-1d88-5550-ad54-70930c83fea5
-- title:
--   P2 M Chow Form Height Comparison  CF C evaluation res G 7b4232c83629: P2 M Chow Form Height Comparison  CF C evaluation res G 7b4232c83629
-- statement:
--   The P2 M Chow Form Height Comparison  CF C evaluation res G 7b4232c83629 construction uses the P2 M Chow Form Height Comparison  CF C evaluation res G 7b4232c83629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L59-L61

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

theorem P2M_ChowFormHeightComparison__CF_C_evaluation_resG_7b4232c83629 {U W : Z.Opens} (h : W ≤ U) {z : Z} (hz : z ∈ W) (a : Γ(Z, U)) :
    Z.evaluation W z hz (resG Z h a) = Z.evaluation U z (h hz) a := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«evaluation_resG» := P2M_ChowFormHeightComparison__CF_C_evaluation_resG_7b4232c83629

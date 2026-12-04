-- Prove2me | Theorems.hex_97.hex_c1.Thm_P2M_ChowFormHeightComparison__CF_C_eval__mul_of_isHomogeneous_7329901511e0
-- name    : P2M_ChowFormHeightComparison__CF_C_eval__mul_of_isHomogeneous_7329901511e0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:16:03.289486+00:00
-- url     : https://prove2.me/theorems/97c1b349-09d4-5abb-bc2c-7f456380fb33
-- title:
--   P2 M Chow Form Height Comparison  CF C eval  mul of is Homogeneous 7329901511e0: P2 M Chow Form Height Comparison  CF C eval  mul of is Homogeneous 7329901511e0
-- statement:
--   The P2 M Chow Form Height Comparison  CF C eval  mul of is Homogeneous 7329901511e0 construction uses the P2 M Chow Form Height Comparison  CF C eval  mul of is Homogeneous 7329901511e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L37-L51

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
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

theorem P2M_ChowFormHeightComparison__CF_C_eval__mul_of_isHomogeneous_7329901511e0 {A : Type} [CommRing A] (f : R →+* A) (c : A) (a : Fin m → A) {n : ℕ}
    {q : MvPolynomial (Fin m) R} (hq : q.IsHomogeneous n) :
    eval₂ f (fun k => c * a k) q = c ^ n * eval₂ f a q := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«eval₂_mul_of_isHomogeneous» := P2M_ChowFormHeightComparison__CF_C_eval__mul_of_isHomogeneous_7329901511e0

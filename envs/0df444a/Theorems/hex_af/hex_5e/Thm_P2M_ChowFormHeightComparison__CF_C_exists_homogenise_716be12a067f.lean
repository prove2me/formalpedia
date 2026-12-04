-- Prove2me | Theorems.hex_af.hex_5e.Thm_P2M_ChowFormHeightComparison__CF_C_exists_homogenise_716be12a067f
-- name    : P2M_ChowFormHeightComparison__CF_C_exists_homogenise_716be12a067f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:15.51161+00:00
-- url     : https://prove2.me/theorems/af5ef720-c846-5b61-99d2-381c7080459c
-- title:
--   P2 M Chow Form Height Comparison  CF C exists homogenise 716be12a067f: P2 M Chow Form Height Comparison  CF C exists homogenise 716be12a067f
-- statement:
--   The P2 M Chow Form Height Comparison  CF C exists homogenise 716be12a067f construction uses the P2 M Chow Form Height Comparison  CF C exists homogenise 716be12a067f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L22-L35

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

theorem P2M_ChowFormHeightComparison__CF_C_exists_homogenise_716be12a067f (k : Fin m) (r : MvPolynomial (Fin m) R) : ∃ (N : ℕ) (r' : MvPolynomial (Fin m) R),
    ∀ (A : Type) [CommRing A] (f : R →+* A) (a b : Fin m → A), (∀ j, a j = b j * a k) →
      eval₂ f a r' = a k ^ N * eval₂ f b r := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«exists_homogenise» := P2M_ChowFormHeightComparison__CF_C_exists_homogenise_716be12a067f

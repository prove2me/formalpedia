-- Prove2me | Theorems.hex_a9.hex_d8.Thm_GlobalTheory_FlagBundle_affSmooth_mvPolynomial
-- name    : GlobalTheory.FlagBundle.affSmooth_mvPolynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:20:47.27655+00:00
-- url     : https://prove2.me/theorems/a9d82478-a963-50ff-9b3f-d827700c1ebd
-- title:
--   Flag Bundle: aff Smooth mv Polynomial
-- statement:
--   The Flag Bundle construction uses the aff Smooth mv Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineSpaceCoveredSmoothOfRelativeDimensionAdd.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineSpaceCoveredSmoothOfRelativeDimensionAdd.lean#L12-L20

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_bf.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineSpaceCoveredSmoothOfRelativeDimensionAdd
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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier

theorem GlobalTheory.FlagBundle.affSmooth_mvPolynomial (R : Type) [CommRing R] [Nontrivial R] (r : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension r R (MvPolynomial (Fin r) R) := by sorry

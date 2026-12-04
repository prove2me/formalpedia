-- Prove2me | Theorems.hex_a9.hex_83.Thm_GlobalTheory_Points_spherePt_surjective
-- name    : GlobalTheory.Points.spherePt_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:16.038999+00:00
-- url     : https://prove2.me/theorems/a9839639-1bf4-5207-a254-590d87ac7139
-- title:
--   Points: sphere Pt surjective
-- statement:
--   The Points construction uses the sphere Pt surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L231-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L231-L239

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.Points.spherePt_surjective (c : R →+* 𝕜) : Function.Surjective (spherePt c N) := by sorry

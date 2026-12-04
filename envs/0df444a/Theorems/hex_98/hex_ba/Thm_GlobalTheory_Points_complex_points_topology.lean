-- Prove2me | Theorems.hex_98.hex_ba.Thm_GlobalTheory_Points_complex_points_topology
-- name    : GlobalTheory.Points.complex_points_topology
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:14.297851+00:00
-- url     : https://prove2.me/theorems/98bac0d1-e696-57e8-897c-117d7da4f51c
-- title:
--   Points: complex points topology
-- statement:
--   The Points construction uses the complex points topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L245-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L245-L259

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open scoped MonObj

theorem GlobalTheory.Points.complex_points_topology :
    (∀ (X : Scheme.{0}) (p : X ⟶ Sp ℂ),
      (IsSeparated p → T2Space (Pts p)) ∧
      (LocallyOfFiniteType p → LocallyCompactSpace (Pts p)) ∧
      (LocallyOfFiniteType p → QuasiCompact p → SecondCountableTopology (Pts p)) ∧
      (IsProjOver p → CompactSpace (Pts p))) ∧
    (∀ N : ℕ, ∃ π : Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1 → Pts (PSpace.str ℂ N),
      (∀ v, (π v).1 = pt (RingHom.id ℂ) v.1.ofLp (span_range_sphere v)) ∧ Continuous π ∧ Function.Surjective π) ∧
    ∀ (A : Over (Sp ℂ)) [GrpObj A], IsTopologicalGroup (𝟙_ (Over (Sp ℂ)) ⟶ A) := by sorry

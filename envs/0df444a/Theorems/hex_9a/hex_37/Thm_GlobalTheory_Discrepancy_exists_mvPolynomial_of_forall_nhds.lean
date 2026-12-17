-- Prove2me | Theorems.hex_9a.hex_37.Thm_GlobalTheory_Discrepancy_exists_mvPolynomial_of_forall_nhds
-- name    : GlobalTheory.Discrepancy.exists_mvPolynomial_of_forall_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:32.834479+00:00
-- url     : https://prove2.me/theorems/9a37315b-113b-59c9-abdb-c29a0e1457f5
-- title:
--   Discrepancy: exists mv Polynomial of forall nhds
-- statement:
--   The Discrepancy construction uses the exists mv Polynomial of forall nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBertiniPolyDiscrepancySncBoundary.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBertiniPolyDiscrepancySncBoundary.lean#L18-L30

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangentStatement
import Definitions.hex_52.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquationStatement
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyEqFormOrderSubWeightedCoordOrdersStatement
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyLtAdaptedCoordsIndependentFunctionStatement
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBertiniPolyDiscrepancySncBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Discrepancy

theorem GlobalTheory.Discrepancy.exists_mvPolynomial_of_forall_nhds {X : Type} [TopologicalSpace X] [CompactSpace X]
    {ι : Type} (P : (ι → ℂ) → X → Prop)
    (h : ∀ x₀ : X, ∃ W : Set X, IsOpen W ∧ x₀ ∈ W ∧ ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧
      ∀ c, MvPolynomial.eval c Q ≠ 0 → ∀ x ∈ W, P c x) :
    ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧ ∀ c, MvPolynomial.eval c Q ≠ 0 → ∀ x, P c x := by sorry

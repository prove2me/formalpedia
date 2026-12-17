-- Prove2me | Theorems.hex_60.hex_b5.Thm_GlobalTheory_ChernPull_conn_eq_sum
-- name    : GlobalTheory.ChernPull.conn_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:58:54.657243+00:00
-- url     : https://prove2.me/theorems/60b5d0c1-5f96-5ca5-839f-884af7aca87b
-- title:
--   Chern Pull: conn eq sum
-- statement:
--   The Chern Pull construction uses the conn eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDet.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDet.lean#L18-L28

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_61.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMulStatement
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.ChernPull
open ReciprocityTheory.L2DbarEstimates (V)
open ComplexConjugate
variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.ChernPull.conn_eq_sum (H : V n → Matrix r r ℂ) (z ζ : V n) :
    conn H z ζ = ∑ c, ζ c • conn H z (coordVec c) := by sorry

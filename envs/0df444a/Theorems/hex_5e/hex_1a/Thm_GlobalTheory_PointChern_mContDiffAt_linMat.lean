-- Prove2me | Theorems.hex_5e.hex_1a.Thm_GlobalTheory_PointChern_mContDiffAt_linMat
-- name    : GlobalTheory.PointChern.mContDiffAt_linMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:18:52.651514+00:00
-- url     : https://prove2.me/theorems/5e1ac27b-e8fc-57b3-bbcd-237195fcddd1
-- title:
--   Point Chern: m Cont Diff At lin Mat
-- statement:
--   The Point Chern construction uses the m Cont Diff At lin Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureModelGramConjMulTransposeInv.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureModelGramConjMulTransposeInv.lean#L23-L28

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_90.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureModelGramConjMulTransposeInv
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
open scoped ComplexOrder
open GlobalTheory GlobalTheory.PointChern
open GlobalTheory.HermFrame Matrix
variable {n p q : ℕ} (Z : ReciprocityTheory.L2DbarEstimates.V n →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ)

theorem GlobalTheory.PointChern.mContDiffAt_linMat (k : WithTop ℕ∞) (x : ReciprocityTheory.L2DbarEstimates.V n) :
    MContDiffAt k (fun u => Z u) x := by sorry

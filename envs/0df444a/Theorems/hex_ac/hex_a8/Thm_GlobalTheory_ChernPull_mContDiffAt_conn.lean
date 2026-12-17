-- Prove2me | Theorems.hex_ac.hex_a8.Thm_GlobalTheory_ChernPull_mContDiffAt_conn
-- name    : GlobalTheory.ChernPull.mContDiffAt_conn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:10:35.521677+00:00
-- url     : https://prove2.me/theorems/aca88072-c86c-52b4-b233-2a39eda3aebe
-- title:
--   Chern Pull: m Cont Diff At conn
-- statement:
--   The Chern Pull construction uses the m Cont Diff At conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDet.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDet.lean#L43-L47

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_61.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMulStatement
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.ChernPull.mContDiffAt_conn {H : V n → Matrix r r ℂ} {y : V n} (h2 : MContDiffAt 2 H y)
    (hu : IsUnit (H y).det) (ξ : V n) : MContDiffAt 1 (fun x => conn H x ξ) y := by sorry

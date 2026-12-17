-- Prove2me | Theorems.hex_cb.hex_40.Thm_GlobalTheory_ChernCalc_HoloPull_curvPoly_comp
-- name    : GlobalTheory.ChernCalc.HoloPull.curvPoly_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:38:25.331243+00:00
-- url     : https://prove2.me/theorems/cb404a1f-1cf4-56f6-88ea-8d3486fec3f1
-- title:
--   Holo Pull: curv Poly comp
-- statement:
--   The Holo Pull construction uses the curv Poly comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePowerPullbackHolomorphic.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePowerPullbackHolomorphic.lean#L40-L48

import Mathlib
import Definitions.hex_ba.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAevalSym
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvPolyPullback
import Definitions.hex_7c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphic
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.HoloPull
variable {n n' : ℕ} {r : Type} [Fintype r] [DecidableEq r] {G : V n → Matrix r r ℂ} {φ : V n' → V n} {w : V n'}

theorem GlobalTheory.ChernCalc.HoloPull.curvPoly_comp (hφ : ContDiffAt ℂ 2 φ w) (hG : MContDiffAt ∞ G (φ w)) (hu : IsUnit (G (φ w)).det) :
    curvPoly (fun x => G (φ x)) w = (subst (fderiv ℂ φ w)).mapMatrix (curvPoly G (φ w)) := by sorry

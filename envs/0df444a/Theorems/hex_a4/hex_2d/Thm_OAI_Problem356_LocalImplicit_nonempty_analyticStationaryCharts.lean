-- Prove2me | Theorems.hex_a4.hex_2d.Thm_OAI_Problem356_LocalImplicit_nonempty_analyticStationaryCharts
-- name    : OAI.Problem356.LocalImplicit.nonempty_analyticStationaryCharts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:06:50.029322+00:00
-- url     : https://prove2.me/theorems/a42ddd8b-b96c-48c0-9193-a3bcd98ee1f5
-- title:
--   Analytic stationary charts exist under three invertibility checks
-- statement:
--   Let $P$ and $S$ be real Banach spaces. Let $G:P\times(S\times S)\to S\times S$ be analytic at $(p,s)$ with $G(p,s)=0$. Suppose $D_sG(p,s)$ is invertible, and both components of the implicit derivative
--   $$
--   -D_sG(p,s)^{-1}\circ D_pG(p,s):P\to S\times S
--   $$
--   are invertible. Then analytic stationary charts exist at $(p,s)$.
--
--   Thus the solution set of $G=0$ near $(p,s)$ is the graph of a branch whose central and opposite coordinates are both analytic diffeomorphisms of the parameter.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/LocalImplicit.lean#L160-L205

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit

open OAI OAI.Problem356 OAI.Problem356.LocalImplicit
universe uP uS
open Filter Set
open scoped Topology ContDiff
variable {P : Type uP} {S : Type uS}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

theorem OAI.Problem356.LocalImplicit.nonempty_analyticStationaryCharts
    (G : P × (S × S) → S × S) (p : P) (s : S × S)
    (hG : ContDiffAt ℝ ω G (p, s)) (hzero : G (p, s) = 0)
    (hinv : (fderiv ℝ G (p, s) ∘L ContinuousLinearMap.inr ℝ P (S × S)).IsInvertible)
    (hcentral : (ContinuousLinearMap.fst ℝ S S ∘L implicitDerivative G p s).IsInvertible)
    (hopposite : (ContinuousLinearMap.snd ℝ S S ∘L implicitDerivative G p s).IsInvertible) :
    Nonempty (AnalyticStationaryCharts G p s) := by sorry

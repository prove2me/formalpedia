-- Prove2me | Theorems.hex_9b.hex_64.Thm_GeneralCK_Certificates_E8TAxisProd0001CertifiedArithmetic_wholeEnclosed_of_contains
-- name    : GeneralCK.Certificates.E8TAxisProd0001CertifiedArithmetic.wholeEnclosed_of_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T03:15:27.389449+00:00
-- url     : https://prove2.me/theorems/9b64377c-6e2b-4786-9cd1-d65d939a66d9
-- title:
--   Mixed remainder coefficient enclosures for E8 production cell 0001
-- statement:
--   If the four stored whole-cell inverse-jet boxes contain the canonical jets at real parameters s and t, then the five stored order-five remainder coefficient intervals enclose the corresponding canonical mixed values at s and t.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/releases/tag/v1.0

import Definitions.hex_eb.hex_20.Def_GeneralCK_E8_Prod0001_graph_mixed_data
import Definitions.hex_32.hex_5c.Def_GeneralCK_E8_first_cell_Taylor_interface
import Definitions.hex_54.hex_4e.Def_GeneralCK_E8_mixed_polynomial_interface
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.MonotoneContinuity

open GeneralCK GeneralCK.Certificates GeneralCK.Certificates.E8TAxisProd0001CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem GeneralCK.Certificates.E8TAxisProd0001CertifiedArithmetic.wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by sorry

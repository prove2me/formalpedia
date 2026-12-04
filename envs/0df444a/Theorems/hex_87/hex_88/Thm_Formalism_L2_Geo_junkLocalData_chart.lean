-- Prove2me | Theorems.hex_87.hex_88.Thm_Formalism_L2_Geo_junkLocalData_chart
-- name    : Formalism.L2.Geo.junkLocalData_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:23:33.10443+00:00
-- url     : https://prove2.me/theorems/87881ced-2441-5c2e-ac05-9b0791dc6ff7
-- title:
--   Geo: junk Local Data chart
-- statement:
--   The Geo construction uses the junk Local Data chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InhabLoc.lean#L671-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InhabLoc.lean#L671-L675

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts NumberField Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7) (r j p : ℕ) (c : CF p) (ρ : ℕ)

theorem Formalism.L2.Geo.junkLocalData_chart {r p : ℕ} (hr : 2 ≤ r) (hp : 2 ≤ p) :
    ∃ (y : (junkLocalData D r j p).DVP) (e : (junkLocalData D r j p).Ext y)
      (χ : (junkLocalData D r j p).Chart (junkLocalData D r j p).Xm y e),
      0 < (junkLocalData D r j p).dvRho y ∧ IsChart (junkLocalData D r j p) χ := by sorry

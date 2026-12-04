-- Prove2me | Theorems.hex_67.hex_cc.Thm_GlobalTheory_NefNumericsModel_riemannRoch_plane
-- name    : GlobalTheory.NefNumericsModel.riemannRoch_plane
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:01:50.1744+00:00
-- url     : https://prove2.me/theorems/67cc2b08-2fb6-595e-8d00-0f1dfe7b5d76
-- title:
--   Nef Numerics Model: riemann Roch plane
-- statement:
--   The Nef Numerics Model construction uses the riemann Roch plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L99-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L99-L116

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_68.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LbH0EqChiStructureModuleOfKrullDimZero_eee0851dcddfa887
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.NefNumericsModel
open ProjSpace
variable (k : Type) [Field k]

theorem GlobalTheory.NefNumericsModel.riemannRoch_plane :
    (fun m : ℕ => (lbH0 k (lbPow (O1 k 2) m) : ℝ) -
      (topSelfIntersection k (O1 k 2) 2 : ℝ) * (m : ℝ) ^ 2 / (2 : ℕ).factorial)
      =O[atTop] fun m : ℕ => (m : ℝ) ^ (((2 : ℕ) : ℤ) - 1) := by sorry

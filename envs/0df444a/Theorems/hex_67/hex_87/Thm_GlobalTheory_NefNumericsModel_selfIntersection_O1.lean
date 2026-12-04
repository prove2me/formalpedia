-- Prove2me | Theorems.hex_67.hex_87.Thm_GlobalTheory_NefNumericsModel_selfIntersection_O1
-- name    : GlobalTheory.NefNumericsModel.selfIntersection_O1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:43:11.435842+00:00
-- url     : https://prove2.me/theorems/6787ba2c-6eb4-5a15-829a-df0673576e04
-- title:
--   Nef Numerics Model: self Intersection O1
-- statement:
--   The Nef Numerics Model construction uses the self Intersection O1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L62-L75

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

theorem GlobalTheory.NefNumericsModel.selfIntersection_O1 (N : ℕ) : topSelfIntersection k (O1 k N) N = 1 := by sorry

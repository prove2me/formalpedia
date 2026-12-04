-- Prove2me | Theorems.hex_76.hex_0e.Thm_GlobalTheory_NefNumericsModel_big_iff_space
-- name    : GlobalTheory.NefNumericsModel.big_iff_space
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:05:41.680666+00:00
-- url     : https://prove2.me/theorems/760ea0cf-98df-5355-aaba-dbb63316ee2e
-- title:
--   Nef Numerics Model: big iff space
-- statement:
--   The Nef Numerics Model construction uses the big iff space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L77-L84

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

theorem GlobalTheory.NefNumericsModel.big_iff_space (N : ℕ) :
    (IsBig k (O1 k N) ↔ 0 < topSelfIntersection k (O1 k N) N) ∧
    (IsBig k (LB.triv (PSpace k (N + 1))) ↔ 0 < topSelfIntersection k (LB.triv (PSpace k (N + 1))) (N + 1)) := by sorry

-- Prove2me | Theorems.hex_6c.hex_8a.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_add
-- name    : PositivityTheory.Xgn.TestGroupPoint.cubN_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:12:42.312229+00:00
-- url     : https://prove2.me/theorems/6c8aee23-a4a9-45c0-ad0a-19bc454af007
-- title:
--   Test Group Point: cub N add
-- statement:
--   The Test Group Point construction uses the cub N add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CubNMulOfPow.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CubNMulOfPow.lean#L19-L32

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}

theorem PositivityTheory.Xgn.TestGroupPoint.cubN_add (h : IsCub θ) (a b : ℕ) (y x : A) :
    cubN θ (a + b) 1 y x = cubN θ a 1 y x * (θ (y ^ a) (y ^ b) x * cubN θ b 1 y x) := by sorry

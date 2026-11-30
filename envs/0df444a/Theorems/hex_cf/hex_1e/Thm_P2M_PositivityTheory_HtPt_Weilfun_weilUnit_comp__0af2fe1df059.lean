-- Prove2me | Theorems.hex_cf.hex_1e.Thm_P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059
-- name    : P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:34.196181+00:00
-- url     : https://prove2.me/theorems/cf1ecb8a-d7b2-4a8b-9880-b35b3417ae51
-- title:
--   P2 M Positivity Theory Ht Pt Weilfun weil Unit comp  0af2fe1df059: P2 M Positivity Theory Ht Pt Weilfun weil Unit comp  0af2fe1df059
-- statement:
--   The P2 M Positivity Theory Ht Pt Weilfun weil Unit comp  0af2fe1df059 construction uses the P2 M Positivity Theory Ht Pt Weilfun weil Unit comp  0af2fe1df059 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L67-L73

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}

theorem P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059 (c : CubicalStr G L) (N : ℕ) {T T' : Over S} (r : T' ⟶ T) {x y : T ⟶ G} (hx : x ^ N = 1)
    (hy : y ^ N = 1) (hx' : (r ≫ x) ^ N = 1) (hy' : (r ≫ y) ^ N = 1) :
    weilUnit c N T' (r ≫ x) (r ≫ y) hx' hy' = pullU r.left ⊤ (weilUnit c N T x y hx hy) := by sorry

alias «PositivityTheory».«HtPt».«Weilfun».«weilUnit_comp'» := P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059

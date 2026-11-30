-- Prove2me | Theorems.hex_9f.hex_db.Thm_PositivityTheory_HtPt_Weilfun_eq_weilUnit_of_comm
-- name    : PositivityTheory.HtPt.Weilfun.eq_weilUnit_of_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:22:19.788277+00:00
-- url     : https://prove2.me/theorems/9fdb4f8d-7581-4ef1-bc2e-9473e13fdf94
-- title:
--   Weilfun: eq weil Unit of comm
-- statement:
--   The Weilfun construction uses the eq weil Unit of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L115-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L115-L139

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

theorem PositivityTheory.HtPt.Weilfun.eq_weilUnit_of_comm (c : CubicalStr G L) (N : ℕ) {T : Over S} [Subsingleton T.left] {x y : T ⟶ G}
    (hx : x ^ N = 1) (hy : y ^ N = 1) (a : Γ(T.left, ⊤)ˣ)
    (h : ∀ θx θy : ThetaGrp G L.L N T, θx.pt = x → θy.pt = y → CommIsOf G L.L N θx θy a) :
    weilUnit c N T x y hx hy = a := by sorry

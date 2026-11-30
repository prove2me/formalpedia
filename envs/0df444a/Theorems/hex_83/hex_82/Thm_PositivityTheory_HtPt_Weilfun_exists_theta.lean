-- Prove2me | Theorems.hex_83.hex_82.Thm_PositivityTheory_HtPt_Weilfun_exists_theta
-- name    : PositivityTheory.HtPt.Weilfun.exists_theta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:53.049218+00:00
-- url     : https://prove2.me/theorems/83824a07-8bbe-4e66-b420-e3d037c62b79
-- title:
--   Weilfun: exists theta
-- statement:
--   The Weilfun construction uses the exists theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L91-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L91-L113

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

theorem PositivityTheory.HtPt.Weilfun.exists_theta (c : CubicalStr G L) (N : ℕ) {T : Over S} [Subsingleton T.left] (z : T.left) (x : T ⟶ G)
    (hx : x ^ N = 1) : ∃ θ : ThetaGrp G L.L N T, θ.pt = x ∧ ∀ J, Good L.L z J → ∃ κ, ∀ y : T ⟶ G,
      val (L := L.L) (φ := ![(snd T G).left, (translPt G θ.pt).left]) (ε := ![(N : ℤ), -(N : ℤ)]) θ.φ
        (lift (𝟙 T) y).left z J = κ * cubN (cubV c z J) N 1 x y := by sorry

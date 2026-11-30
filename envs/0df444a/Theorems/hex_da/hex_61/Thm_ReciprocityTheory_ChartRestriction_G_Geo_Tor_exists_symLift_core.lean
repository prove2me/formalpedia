-- Prove2me | Theorems.hex_da.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_symLift_core
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_symLift_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:08.060262+00:00
-- url     : https://prove2.me/theorems/da6194e5-1215-59a7-899c-ea578428a81e
-- title:
--   Tor: exists sym Lift core
-- statement:
--   The Tor construction uses the exists sym Lift core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSymLiftCore.lean#L213-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSymLiftCore.lean#L213-L336

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hG : GlobalFnsSt)
  (hA : IsAbelianScheme A)
include c hG hA

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_symLift_core (hs : L.IsSymmetric) {T : Over S} (x : T ⟶ A) {k n : ℕ} {k' : ℤ} (hk : k' = k) (hn : Odd n)
    (hxk : x ^ k = 1) (hxn : x ^ n = 1) (hloc : ∀ y : T ⟶ A, y ^ k = 1 → GenOf L.L fun _ _ h => h y.left ^ k) :
    ∃ W : ThetaGrp A L.L k' T, SymLift A L.L k' n x W := by sorry

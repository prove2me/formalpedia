-- Prove2me | Theorems.hex_5c.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isReduced_sec_of_smooth
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.isReduced_sec_of_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:08.972914+00:00
-- url     : https://prove2.me/theorems/5cffc55a-a08f-537b-a8cd-8adfbe243d38
-- title:
--   Tor: is Reduced sec of smooth
-- statement:
--   The Tor construction uses the is Reduced sec of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L209-L216

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.isReduced_sec_of_smooth {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Sp K) [Smooth q] {U : X.Opens}
    (hU : IsAffineOpen U) : _root_.IsReduced Γ(X, U) := by sorry

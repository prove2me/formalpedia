-- Prove2me | Theorems.hex_b3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_mul
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.GV.mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:30:28.400566+00:00
-- url     : https://prove2.me/theorems/b3e1db61-c655-5e0a-b6b2-5147ec372ef1
-- title:
--   GV: mul
-- statement:
--   The GV construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSymLiftCore.lean#L126-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSymLiftCore.lean#L126-L136

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul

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
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U} {v v'}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.GV.mul (a : GV M F v) (b : GV M F' v') :
    GV M (fun U _ h => F U h * F' U h) fun Z r z J => v Z r z J * v' Z r z J := by sorry

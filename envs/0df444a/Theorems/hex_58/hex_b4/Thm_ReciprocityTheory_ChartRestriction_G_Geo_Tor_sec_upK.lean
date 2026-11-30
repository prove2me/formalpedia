-- Prove2me | Theorems.hex_58.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_upK
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_upK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:36:32.009441+00:00
-- url     : https://prove2.me/theorems/58b48a12-d317-54dd-bd39-ce6ecb8fc627
-- title:
--   Tor: sec up K
-- statement:
--   The Tor construction uses the sec up K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/SecMoveK.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/SecMoveK.lean#L56-L67

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_36.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecMoveK
import Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull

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
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K']
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
  {φ' : K → (Y ⟶ X')} {ε : K → ℤ}
include hw hL hL'

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_upK (s : LB.Sec (LB.LinComb L' φ' ε)) : ∃ s' : LB.Sec (LB.LinComb L (fun k => φ' k ≫ F) ε),
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) J J', Good L z J → Good L' z J' → sval s' r z J =
      (pw w φ' ε r z (fun k => J (r ≫ φ' k ≫ F)) fun k => J' (r ≫ φ' k)).val * sval s r z J' := by sorry

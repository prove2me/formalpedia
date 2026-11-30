-- Prove2me | Theorems.hex_bb.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_isAdd
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_isAdd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:31:17.370097+00:00
-- url     : https://prove2.me/theorems/bb65edd6-a6fa-4a3d-9ef4-dbe61ef41211
-- title:
--   Tor: uw RQe is Add
-- statement:
--   The Tor construction uses the uw RQe is Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/UwRQeIsNsmul.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/UwRQeIsNsmul.lean#L136-L148

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_isAdd {g g' g'' : Out.GtPtF D F} (h : g.IsAdd g' g'') :
    (uwRQe_ext D f hf g).IsAdd (uwRQe_ext D f hf g') (uwRQe_ext D f hf g'') := by sorry

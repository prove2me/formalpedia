-- Prove2me | Theorems.hex_aa.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_loc_surj
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.loc_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:03.070252+00:00
-- url     : https://prove2.me/theorems/aacc0fdc-16e0-5595-b657-edcf44ee0acc
-- title:
--   Tor: loc surj
-- statement:
--   The Tor construction uses the loc surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSecNeObj.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSecNeObj.lean#L19-L61

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (Sg : Submonoid S) [IsLocalization Sg T] {X X' : Scheme.{0}}
  {p : X ⟶ Sp S} {p' : X' ⟶ Sp T} {φ : X' ⟶ X} (H : IsPullback φ p' p (spMap (algebraMap S T)))
include H

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.loc_surj {V : X.Opens} (hV : IsAffineOpen V) (x : Γ(X', φ ⁻¹ᵁ V)) : ∃ s ∈ Sg, ∃ y : Γ(X, V),
    ∀ z, φ z ∈ V → gs φ z V y = cst (φ ≫ p) z s * gs (𝟙 X') z _ x := by sorry

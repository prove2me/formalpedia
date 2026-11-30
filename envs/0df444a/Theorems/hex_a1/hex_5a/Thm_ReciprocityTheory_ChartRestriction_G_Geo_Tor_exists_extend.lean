-- Prove2me | Theorems.hex_a1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_extend
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:13:26.822057+00:00
-- url     : https://prove2.me/theorems/a15adf5e-846a-5882-a383-6a2db2b76c97
-- title:
--   Tor: exists extend
-- statement:
--   The Tor construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSecNeObj.lean#L88-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSecNeObj.lean#L88-L180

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

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_extend [CompactSpace X] [IsSeparated p] {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB)
    {w : LB.Iso L' (L.pull φ)} (hw : PGen w) (τ : LB.Sec L') : ∃ s ∈ Sg, ∃ σ : LB.Sec L, ∀ z j k, φ z ∈ L.U j → z ∈ L'.U k →
      gs φ z _ (σ.f j) = cst (φ ≫ p) z s * ((gw w (𝟙 X') z j k).val * gs (𝟙 X') z _ (τ.f k)) := by sorry

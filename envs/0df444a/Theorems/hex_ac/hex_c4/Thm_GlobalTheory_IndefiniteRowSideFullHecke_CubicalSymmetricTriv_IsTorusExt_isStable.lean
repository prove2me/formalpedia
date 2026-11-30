-- Prove2me | Theorems.hex_ac.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CubicalSymmetricTriv_IsTorusExt_isStable
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsTorusExt.isStable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:16.636777+00:00
-- url     : https://prove2.me/theorems/acc4bff2-ac6f-451c-b4fc-b16c1db737aa
-- title:
--   Is Torus Ext: is Stable
-- statement:
--   The Is Torus Ext construction uses the is Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/CubicalSymmetricTriv.lean#L261-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/CubicalSymmetricTriv.lean#L261-L269

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
variable {B : Over S} [GrpObj B]

theorem GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsTorusExt.isStable {i : splitTorus S X ⟶ G} {q : G ⟶ B} (h : IsTorusExt i q)
    (V : B.left.Opens) : IsStable i (q.left ⁻¹ᵁ V) := by sorry

-- Prove2me | Theorems.hex_9c.hex_d8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CubicalSymmetricTriv_IsBiextTriv_axes
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsBiextTriv.axes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:20.20685+00:00
-- url     : https://prove2.me/theorems/9cd8d150-294a-47d5-ad02-5d676ecc6aff
-- title:
--   Is Biext Triv: axes
-- statement:
--   The Is Biext Triv construction uses the axes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/CubicalSymmetricTriv.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/CubicalSymmetricTriv.lean#L110-L119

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
variable {S : Scheme.{0}} {H G : Over S} [GrpObj H] [IsCommMonObj H] [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsBiextTriv.axes {L : RigLB G} {c : CubicalStr G L} {i : H ⟶ G} [IsMonHom i]
    {s : LB.Gen (lamOn i L.L)} (h : IsBiextTriv c i s) {T : Over S} {z : T.left}
    {J : (T.left ⟶ G.left) → L.L.ι} (hJ : Good L.L z J) (t : T ⟶ H) (x : T ⟶ G) :
    lamV s z J 1 x = 1 ∧ lamV s z J t 1 = 1 := by sorry

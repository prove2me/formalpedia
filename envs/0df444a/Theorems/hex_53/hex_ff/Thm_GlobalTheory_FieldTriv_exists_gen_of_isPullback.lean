-- Prove2me | Theorems.hex_53.hex_ff.Thm_GlobalTheory_FieldTriv_exists_gen_of_isPullback
-- name    : GlobalTheory.FieldTriv.exists_gen_of_isPullback
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:44.179822+00:00
-- url     : https://prove2.me/theorems/53ff92c4-409f-5637-b2d9-515d86123fbe
-- title:
--   Field Triv: exists gen of is Pullback
-- statement:
--   The Field Triv construction uses the exists gen of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGenOfFieldExtension.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGenOfFieldExtension.lean#L15-L37

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfFieldExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.FieldTriv

theorem GlobalTheory.FieldTriv.exists_gen_of_isPullback {k k' : Type} [Field k] [Field k'] (β : k →+* k') {X X' : Scheme.{0}}
    (f : X ⟶ Sp k) [IsProper f] [GeometricallyIntegral f] (π : X' ⟶ X) (p : X' ⟶ Sp k')
    (H : IsPullback π p f (spMap β)) {N : LB X} (hN : N.IsLB) (t : (N.pull π).Gen) (ht : t.IsGen) :
    ∃ u : N.Gen, u.IsGen := by sorry

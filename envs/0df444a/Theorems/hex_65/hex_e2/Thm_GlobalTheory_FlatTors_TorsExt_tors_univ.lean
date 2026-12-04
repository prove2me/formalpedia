-- Prove2me | Theorems.hex_65.hex_e2.Thm_GlobalTheory_FlatTors_TorsExt_tors_univ
-- name    : GlobalTheory.FlatTors.TorsExt.tors_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:14.237487+00:00
-- url     : https://prove2.me/theorems/65e23e33-43db-5295-91d5-30329cae25dd
-- title:
--   Tors Ext: tors univ
-- statement:
--   The Tors Ext construction uses the tors univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionDescentFiniteEtaleCover.lean#L187-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionDescentFiniteEtaleCover.lean#L187-L195

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsExt
variable {R : Type} [CommRing R] [IsDomain R] {W : (Sp R).Opens} {G : Over (Sp R)} [GrpObj G] {k : ℕ}

theorem GlobalTheory.FlatTors.TorsExt.tors_univ {Z : Over W.toScheme} {n : overW W Z ⟶ G}
    (univ : ∀ (T : Over W.toScheme) (x : overW W T ⟶ G), x ^ k = 1 → ∃! h : T ⟶ Z, (Over.map W.ι).map h ≫ n = x)
    (T : Over (Sp R)) (t : T.left ⟶ W.toScheme) (ht : t ≫ W.ι = T.hom) (x : T ⟶ G) (hx : x ^ k = 1) :
    ∃! h : T.left ⟶ Z.left, h ≫ Z.hom = t ∧ h ≫ n.left = x.left := by sorry

-- Prove2me | Theorems.hex_cc.hex_55.Thm_PositivityTheory_HtPt_Mh_chi_ext
-- name    : PositivityTheory.HtPt.Mh.chi_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:49:16.665408+00:00
-- url     : https://prove2.me/theorems/cc55d9d4-376c-5d78-b457-26dcd0670264
-- title:
--   Mh: chi ext
-- statement:
--   The Mh construction uses the chi ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MhTorusA.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MhTorusA.lean#L77-L87

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_7b.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhBase
import Definitions.hex_75.hex_70.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhTorusA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mh
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]

theorem PositivityTheory.HtPt.Mh.chi_ext {Y : Scheme.{0}} {g h : Y ⟶ (splitTorus S X).left}
    (w : g ≫ (splitTorus S X).hom = h ≫ (splitTorus S X).hom) (e : ∀ x, chi g x = chi h x) : g = h := by sorry

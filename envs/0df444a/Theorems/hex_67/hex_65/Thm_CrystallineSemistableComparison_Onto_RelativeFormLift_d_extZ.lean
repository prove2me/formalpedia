-- Prove2me | Theorems.hex_67.hex_65.Thm_CrystallineSemistableComparison_Onto_RelativeFormLift_d_extZ
-- name    : CrystallineSemistableComparison.Onto.RelativeFormLift.d_extZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:00:46.50362+00:00
-- url     : https://prove2.me/theorems/6765d1f9-f877-5a3c-9400-6b51c82829fc
-- title:
--   Relative Form Lift: d ext Z
-- statement:
--   The Relative Form Lift construction uses the d ext Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/RelLiftOf.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/RelLiftOf.lean#L31-L39

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_fd.hex_6f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_RelLiftOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory.CatH (face toLast)
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.RelativeFormLift
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.Onto.RelativeFormLift.d_extZ {Q : ObjectProperty C} (hQ : Cosieve Q) {n : ℕ} (b : CH.Cn (Q.ι ⋙ F) n) (s : ComposableArrows C (n + 1))
    (hs : Q (s.obj 0)) : CH.d F n (extZ F hQ b) s = CH.d (Q.ι ⋙ F) n b (liftS hQ s hs) := by sorry

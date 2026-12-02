-- Prove2me | Theorems.hex_56.hex_9f.Thm_CrystallineSemistableComparison_TwSeq_loc_of_img
-- name    : CrystallineSemistableComparison.TwSeq.loc_of_img
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:27.318326+00:00
-- url     : https://prove2.me/theorems/569f9d26-c6ef-53c0-8745-e6125226f1fc
-- title:
--   Tw Seq: loc of img
-- statement:
--   The Tw Seq construction uses the loc of img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/MorphZeroOfSec.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/MorphZeroOfSec.lean#L46-L49

import Mathlib
import Definitions.hex_2d.hex_02.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_TwGenRes
import Definitions.hex_ef.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSectionLemmas
import Definitions.hex_01.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_LocBind
import Definitions.hex_15.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_RootLoc
import Definitions.hex_41.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_MorphZeroOfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.TwSeq
open GlobalTheory.EtC

theorem CrystallineSemistableComparison.TwSeq.loc_of_img {R : Type} [CommRing R] {X Y : Shv R} (f : X ⟶ Y) {U V : Scheme.{0}} (g : V ⟶ U) (y : Sec Y U)
    (x : Sec X V) (hx : Sec.map f x = Sec.res g y) :
    Loc V fun W k => ∃ x' : Sec X W, Sec.map f x' = Sec.res (k ≫ g) y := by sorry

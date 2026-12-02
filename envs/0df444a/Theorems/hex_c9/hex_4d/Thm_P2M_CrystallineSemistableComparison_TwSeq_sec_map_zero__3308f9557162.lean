-- Prove2me | Theorems.hex_c9.hex_4d.Thm_P2M_CrystallineSemistableComparison_TwSeq_sec_map_zero__3308f9557162
-- name    : P2M_CrystallineSemistableComparison_TwSeq_sec_map_zero__3308f9557162
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:26.99593+00:00
-- url     : https://prove2.me/theorems/c94d6ce1-4868-5c89-8fa9-f9681dc43539
-- title:
--   P2 M Crystalline Semistable Comparison Tw Seq sec map zero  3308f9557162: P2 M Crystalline Semistable Comparison Tw Seq sec map zero  3308f9557162
-- statement:
--   The P2 M Crystalline Semistable Comparison Tw Seq sec map zero  3308f9557162 construction uses the P2 M Crystalline Semistable Comparison Tw Seq sec map zero  3308f9557162 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/MorphZeroOfSec.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/MorphZeroOfSec.lean#L29-L30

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

theorem P2M_CrystallineSemistableComparison_TwSeq_sec_map_zero__3308f9557162 {R : Type} [CommRing R] {X Y : Shv R} (f : X ⟶ Y) {U : Scheme.{0}} : Sec.map f (0 : Sec X U) = 0 := by sorry

alias «CrystallineSemistableComparison».«TwSeq».«sec_map_zero'» := P2M_CrystallineSemistableComparison_TwSeq_sec_map_zero__3308f9557162

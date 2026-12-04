-- Prove2me | Theorems.hex_a9.hex_76.Thm_P2M_CrystallineSemistableComparison_B_cl__apply_7cc798adb02d
-- name    : P2M_CrystallineSemistableComparison_B_cl__apply_7cc798adb02d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:17.64603+00:00
-- url     : https://prove2.me/theorems/a976e34a-9a2b-52d7-83b3-97e9dcc9a856
-- title:
--   P2 M Crystalline Semistable Comparison B cl  apply 7cc798adb02d: P2 M Crystalline Semistable Comparison B cl  apply 7cc798adb02d
-- statement:
--   The P2 M Crystalline Semistable Comparison B cl  apply 7cc798adb02d construction uses the P2 M Crystalline Semistable Comparison B cl  apply 7cc798adb02d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L161-L162

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)

theorem P2M_CrystallineSemistableComparison_B_cl__apply_7cc798adb02d (k : Fin m) (p : ℕ) (z : Cn G p) (s : ComposableArrows (NE m) p) :
    clα G k p z s = (G.map (leIns k _)).hom (z s) := by sorry

alias «CrystallineSemistableComparison».«B».«clα_apply» := P2M_CrystallineSemistableComparison_B_cl__apply_7cc798adb02d

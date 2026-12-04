-- Prove2me | Theorems.hex_7e.hex_d1.Thm_P2M_CrystallineSemistableComparison_B_GamDat___full_77b6a514fd3c
-- name    : P2M_CrystallineSemistableComparison_B_GamDat___full_77b6a514fd3c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:55:55.668611+00:00
-- url     : https://prove2.me/theorems/7ed101d6-d1ad-5d64-9dd4-d02a316ddbf9
-- title:
--   P2 M Crystalline Semistable Comparison B Gam Dat   full 77b6a514fd3c: P2 M Crystalline Semistable Comparison B Gam Dat   full 77b6a514fd3c
-- statement:
--   The P2 M Crystalline Semistable Comparison B Gam Dat   full 77b6a514fd3c construction uses the P2 M Crystalline Semistable Comparison B Gam Dat   full 77b6a514fd3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/GamDat.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/GamDat.lean#L92-L101

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a7.hex_d7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CmAugCocycle
import Definitions.hex_f5.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FFible
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Definitions.hex_5e.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FibInit
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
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
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
open CrystallineSemistableComparison.B.GamDat
variable {Γ : Type} [CommMonoid Γ] {D : C} {γ : Γ →* End D} {j : C' ⥤ C} {t : C'} (P : GamDat γ j t)

theorem P2M_CrystallineSemistableComparison_B_GamDat___full_77b6a514fd3c [j.Full] [j.Faithful] : P.Ψ.Full := by sorry

alias «CrystallineSemistableComparison».«B».«GamDat».«Ψ_full» := P2M_CrystallineSemistableComparison_B_GamDat___full_77b6a514fd3c

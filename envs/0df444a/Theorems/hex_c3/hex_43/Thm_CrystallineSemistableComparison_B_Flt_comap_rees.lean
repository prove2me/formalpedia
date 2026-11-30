-- Prove2me | Theorems.hex_c3.hex_43.Thm_CrystallineSemistableComparison_B_Flt_comap_rees
-- name    : CrystallineSemistableComparison.B.Flt.comap_rees
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:01.138971+00:00
-- url     : https://prove2.me/theorems/c343881f-8ba9-5aba-bbe9-ed1d93731d82
-- title:
--   Flt: comap rees
-- statement:
--   The Flt construction uses the comap rees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/XSmulSucc.lean#L110-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/XSmulSucc.lean#L110-L110

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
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
noncomputable section
open CategoryTheory Polynomial
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
open CrystallineSemistableComparison.B.Flt
variable {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)

theorem CrystallineSemistableComparison.B.Flt.comap_rees (G : C' ⥤ C) : (Φ.comap G).rees = G ⋙ Φ.rees := by sorry

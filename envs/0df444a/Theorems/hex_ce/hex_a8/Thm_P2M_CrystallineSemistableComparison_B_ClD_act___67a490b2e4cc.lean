-- Prove2me | Theorems.hex_ce.hex_a8.Thm_P2M_CrystallineSemistableComparison_B_ClD_act___67a490b2e4cc
-- name    : P2M_CrystallineSemistableComparison_B_ClD_act___67a490b2e4cc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:07.193708+00:00
-- url     : https://prove2.me/theorems/cea8488f-e6e4-574f-a951-4fcde2c12bd0
-- title:
--   P2 M Crystalline Semistable Comparison B Cl D act   67a490b2e4cc: P2 M Crystalline Semistable Comparison B Cl D act   67a490b2e4cc
-- statement:
--   The P2 M Crystalline Semistable Comparison B Cl D act   67a490b2e4cc construction uses the P2 M Crystalline Semistable Comparison B Cl D act   67a490b2e4cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L229-L231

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
open CrystallineSemistableComparison.B.ClD
variable {R : Type} [CommRing R] {A : Type} [CommRing A] {m : ℕ} {G : NE m ⥤ ModuleCat.{w} R}
  {M : Type w'} [AddCommGroup M] [Module R M] (D : ClD G M A)

theorem P2M_CrystallineSemistableComparison_B_ClD_act___67a490b2e4cc (k : Fin m) (p : ℕ) (a : A) (z : Cn G p) :
    clα G k p (clAct G D.ρ p a z) = clAct (clL k ⋙ clU k ⋙ G) (fun S => D.ρ (ins k S)) p a (clα G k p z) := by sorry

alias «CrystallineSemistableComparison».«B».«ClD».«act_α» := P2M_CrystallineSemistableComparison_B_ClD_act___67a490b2e4cc

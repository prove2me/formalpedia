-- Prove2me | Theorems.hex_59.hex_72.Thm_CrystallineSemistableComparison_B_cl_bij
-- name    : CrystallineSemistableComparison.B.cl_bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:20.259894+00:00
-- url     : https://prove2.me/theorems/59721685-a344-52ba-b68a-be937d85dad5
-- title:
--   B: cl bij
-- statement:
--   The B construction uses the cl bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L75-L92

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

theorem CrystallineSemistableComparison.B.cl_bij {X : Type w} [AddCommGroup X] [Module R X] (ρS : A →+* Module.End R X) {m : ℕ} (f : Fin m → A)
    (T : Finset (Fin m)) (h : ∀ k ∈ T, Function.Bijective (ρS (f k))) (n : ℕ) :
    Function.Bijective (ρS ((∏ k ∈ T, f k) ^ n)) := by sorry

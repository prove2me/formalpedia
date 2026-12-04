-- Prove2me | Theorems.hex_d8.hex_ce.Thm_CrystallineSemistableComparison_Pb_powK_pull
-- name    : CrystallineSemistableComparison.Pb.powK_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:43:47.498206+00:00
-- url     : https://prove2.me/theorems/d8ce2850-3f95-5b3b-9497-c9d0c07e3daa
-- title:
--   Pb: pow K pull
-- statement:
--   The Pb construction uses the pow K pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PowKPull.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PowKPull.lean#L15-L45

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.powK_pull {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {C : Type 1} [Category.{0} C]
    (g : C ⥤ Thick (smFun X q)) (c : HdR q 2) (z : CH.Cn (CH.modF (g ⋙ thA (smFun X q))) 2) (hz : CH.d _ 2 z = 0)
    (hcz : (CH.cx _).cls z hz = (CH.Mor.restrict (O (smFun X q)) g).pull 2 c) (k : ℕ) :
    ∃ h, (CH.cx _).cls (cupPowC (g ⋙ thA (smFun X q)) z k) h = (CH.Mor.restrict (O (smFun X q)) g).pull (2 * k) (powK q c k) := by sorry

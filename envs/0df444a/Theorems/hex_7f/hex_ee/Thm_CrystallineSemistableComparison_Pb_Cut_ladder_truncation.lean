-- Prove2me | Theorems.hex_7f.hex_ee.Thm_CrystallineSemistableComparison_Pb_Cut_ladder_truncation
-- name    : CrystallineSemistableComparison.Pb.Cut.ladder_truncation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:09:22.14957+00:00
-- url     : https://prove2.me/theorems/7feea37a-c664-512c-aeb4-ba1fe866b679
-- title:
--   Cut: ladder truncation
-- statement:
--   The Cut construction uses the ladder truncation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/CriterionTruncation.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/CriterionTruncation.lean#L69-L71

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
open CrystallineSemistableComparison.Pb.Cut
variable (E : Frame Φ (d + 1))
variable {E} (Q : Poly Φ)

theorem CrystallineSemistableComparison.Pb.Cut.ladder_truncation {a b : ℤ → IdF Φ.A} {r : ℤ} (h : Q.Ladder a b r) :
    (Q1 Q).Ladder (fun r => (a r).res (U E)) (fun r => (b r).res (U E)) r := by sorry

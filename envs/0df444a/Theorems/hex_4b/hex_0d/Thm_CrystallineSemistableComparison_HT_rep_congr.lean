-- Prove2me | Theorems.hex_4b.hex_0d.Thm_CrystallineSemistableComparison_HT_rep_congr
-- name    : CrystallineSemistableComparison.HT.rep_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:57:09.562916+00:00
-- url     : https://prove2.me/theorems/4b0d77d1-e1ba-5cd6-96a6-952667d2f844
-- title:
--   HT: rep congr
-- statement:
--   The HT construction uses the rep congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ClsZeroOfRep.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ClsZeroOfRep.lean#L69-L72

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem CrystallineSemistableComparison.HT.rep_congr {a b : IdF A} {n : ℕ} {z z' : ∀ s : ComposableArrows C n, A.obj (s.obj (Fin.last n))}
    (h : ∀ s, z s - z' s ∈ b.S _) {c : CH.H (sq a b) n} (hc : Rep a b z c) : Rep a b z' c := by sorry

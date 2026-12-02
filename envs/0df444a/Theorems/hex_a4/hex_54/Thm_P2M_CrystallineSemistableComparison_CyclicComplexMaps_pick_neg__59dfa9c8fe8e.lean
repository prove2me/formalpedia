-- Prove2me | Theorems.hex_a4.hex_54.Thm_P2M_CrystallineSemistableComparison_CyclicComplexMaps_pick_neg__59dfa9c8fe8e
-- name    : P2M_CrystallineSemistableComparison_CyclicComplexMaps_pick_neg__59dfa9c8fe8e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:14.576288+00:00
-- url     : https://prove2.me/theorems/a4548889-9956-5f87-8212-385c0164f1eb
-- title:
--   P2 M Crystalline Semistable Comparison Cyclic Complex Maps pick neg  59dfa9c8fe8e: P2 M Crystalline Semistable Comparison Cyclic Complex Maps pick neg  59dfa9c8fe8e
-- statement:
--   The P2 M Crystalline Semistable Comparison Cyclic Complex Maps pick neg  59dfa9c8fe8e construction uses the P2 M Crystalline Semistable Comparison Cyclic Complex Maps pick neg  59dfa9c8fe8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/PickNeg.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/PickNeg.lean#L23-L25

import Mathlib
import Definitions.hex_d6.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BockOf
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
import Definitions.hex_3f.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_PickNeg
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison
open GlobalTheory.EtC
open CrystallineSemistableComparison.CyclicComplexMaps

theorem P2M_CrystallineSemistableComparison_CyclicComplexMaps_pick_neg__59dfa9c8fe8e {α : Type*} [Zero α] {P : α → Prop} (h : ¬ ∃ a, P a) : pick P = 0 := by sorry

alias «CrystallineSemistableComparison».«CyclicComplexMaps».«pick_neg'» := P2M_CrystallineSemistableComparison_CyclicComplexMaps_pick_neg__59dfa9c8fe8e

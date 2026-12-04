-- Prove2me | Theorems.hex_80.hex_01.Thm_CrystallineSemistableComparison_D_test_clause
-- name    : CrystallineSemistableComparison.D.test_clause
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:48:39.529091+00:00
-- url     : https://prove2.me/theorems/8001946f-f9a8-5940-8f3f-b7a2a9d906ae
-- title:
--   D: test clause
-- statement:
--   The D construction uses the test clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SplitClause.lean#L42-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SplitClause.lean#L42-L102

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_eb.hex_f4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SplitClause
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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.D.test_clause (N : Type) [AddCommGroup N] [Module (Ob l) N] (M : ℕ) (hN : ∀ x : N, pFlat l ^ M • x = 0)
    (B : Type) [CommRing B] [Algebra (Ob l) B] (hB : Pf l B) (hA : AIC B) (hV : VAL (algebraMap (Ob l) B (rt l 0))) :
    ∃ (t₀ : Test l) (g : pfOb (R := Ob l) B hB ⟶ (testι l ⋙ toPf l).obj t₀),
      (∀ (t : Test l) (y : pfOb (R := Ob l) B hB ⟶ (testι l ⋙ toPf l).obj t), ∃! φ : t₀ ⟶ t, g ≫ (testι l ⋙ toPf l).map φ = y) ∧
      Almost (Ideal.span (Set.range (rt l))) ((tensF l (Ob l) N).map g).hom := by sorry

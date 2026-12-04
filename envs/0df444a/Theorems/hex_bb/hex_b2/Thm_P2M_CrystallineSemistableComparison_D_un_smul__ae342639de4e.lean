-- Prove2me | Theorems.hex_bb.hex_b2.Thm_P2M_CrystallineSemistableComparison_D_un_smul__ae342639de4e
-- name    : P2M_CrystallineSemistableComparison_D_un_smul__ae342639de4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:55.223444+00:00
-- url     : https://prove2.me/theorems/bbb2ca81-791d-5989-837c-a3c5d7f340a7
-- title:
--   P2 M Crystalline Semistable Comparison D un smul  ae342639de4e: P2 M Crystalline Semistable Comparison D un smul  ae342639de4e
-- statement:
--   The P2 M Crystalline Semistable Comparison D un smul  ae342639de4e construction uses the P2 M Crystalline Semistable Comparison D un smul  ae342639de4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L102-L104

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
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
open PAlg
variable {l : ℕ} [Fact l.Prime]

theorem P2M_CrystallineSemistableComparison_D_un_smul__ae342639de4e (A : PAlg l) (n : ℕ) (a : Ainf l) (x : A.W) :
    (show (UnF l n).obj A from Ideal.Quotient.mk _ (A.th (A.sW a * x))) = RingHom.id (Ainf l) a • (show (UnF l n).obj A from Ideal.Quotient.mk _ (A.th x)) := by sorry

alias «CrystallineSemistableComparison».«D».«un_smul'» := P2M_CrystallineSemistableComparison_D_un_smul__ae342639de4e

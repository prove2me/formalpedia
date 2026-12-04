-- Prove2me | Theorems.hex_b1.hex_f8.Thm_CrystallineSemistableComparison_D_fv_smul
-- name    : CrystallineSemistableComparison.D.fv_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:06:56.873156+00:00
-- url     : https://prove2.me/theorems/b1f85b74-2284-5239-892a-ff3b953a7c2e
-- title:
--   D: fv smul
-- statement:
--   The D construction uses the fv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L85-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L85-L85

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

theorem CrystallineSemistableComparison.D.fv_smul {A : PAlg l} {n r : ℕ} (a : Acris l) (z : (FilF l n r).obj A) : fv (a • z) = A.cris n a * fv z := by sorry

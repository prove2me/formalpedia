-- Prove2me | Theorems.hex_bf.hex_99.Thm_CrystallineSemistableComparison_D_rho_bij
-- name    : CrystallineSemistableComparison.D.rho_bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:49.982451+00:00
-- url     : https://prove2.me/theorems/bf99cda4-b60d-5dda-b0b0-8d7aaf6e64e6
-- title:
--   D: rho bij
-- statement:
--   The D construction uses the rho bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/FlagDomainConjHostXiEqNeg.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/FlagDomainConjHostXiEqNeg.lean#L46-L53

import Mathlib
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_8e.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_MulQExact
import Definitions.hex_45.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_FlagDomainConjHostXiEqNeg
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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
variable (A : PAlg l)

theorem CrystallineSemistableComparison.D.rho_bij (hU : RU l) : Function.Bijective (rho A) := by sorry

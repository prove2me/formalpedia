-- Prove2me | Theorems.hex_ad.hex_6a.Thm_CrystallineSemistableComparison_D_tau1_bijective
-- name    : CrystallineSemistableComparison.D.tau1_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:34.754144+00:00
-- url     : https://prove2.me/theorems/ad6adda4-3d57-4fec-9a87-b43efe126e64
-- title:
--   D: tau1 bijective
-- statement:
--   The D construction uses the tau1 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/FlagDomainConjHostXiEqNeg.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/FlagDomainConjHostXiEqNeg.lean#L81-L83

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

theorem CrystallineSemistableComparison.D.tau1_bijective (hU : RU l) : Function.Bijective (tau1 A) := by sorry

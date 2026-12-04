-- Prove2me | Theorems.hex_d4.hex_24.Thm_CrystallineSemistableComparison_D_injUpTo_span
-- name    : CrystallineSemistableComparison.D.injUpTo_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:48:34.564478+00:00
-- url     : https://prove2.me/theorems/d4249fef-5096-5564-9360-e9275aba1b95
-- title:
--   D: inj Up To span
-- statement:
--   The D construction uses the inj Up To span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/ExactUpToSpan.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/ExactUpToSpan.lean#L23-L30

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_6e.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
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
universe v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable {R : Type} [CommRing R] {p : ℕ}

theorem CrystallineSemistableComparison.D.injUpTo_span {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (S : Set R)
    (f : M →ₗ[R] N) (h : ∀ s ∈ S, InjUpTo s f) : ∀ s ∈ Ideal.span S, InjUpTo s f := by sorry

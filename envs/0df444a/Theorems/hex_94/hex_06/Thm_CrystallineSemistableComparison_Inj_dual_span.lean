-- Prove2me | Theorems.hex_94.hex_06.Thm_CrystallineSemistableComparison_Inj_dual_span
-- name    : CrystallineSemistableComparison.Inj.dual_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:21.230204+00:00
-- url     : https://prove2.me/theorems/940634e8-498d-47f2-a9db-9ee208b2bcee
-- title:
--   Inj: dual span
-- statement:
--   The Inj construction uses the dual span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/RedAbs.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/RedAbs.lean#L5-L19

import Mathlib
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj

theorem CrystallineSemistableComparison.Inj.dual_span {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Module.Dual k V) (hf : ∀ v, (∀ i, f i v = 0) → v = 0) (g : Module.Dual k V) :
    ∃ c : ι → k, ∀ v, g v = ∑ i, c i * f i v := by sorry

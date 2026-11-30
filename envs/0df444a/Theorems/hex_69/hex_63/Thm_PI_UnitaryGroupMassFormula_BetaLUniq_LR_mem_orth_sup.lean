-- Prove2me | Theorems.hex_69.hex_63.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_mem_orth_sup
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.LR.mem_orth_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:45:33.419875+00:00
-- url     : https://prove2.me/theorems/6963328b-51bc-5ff8-8063-e9d5c7ec21a7
-- title:
--   LR: mem orth sup
-- statement:
--   The LR construction uses the mem orth sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L36-L44

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.LR.mem_orth_sup {U U' : Submodule E S.V} {v : S.V} :
    v ∈ orth S (U ⊔ U') ↔ v ∈ orth S U ∧ v ∈ orth S U' := by sorry

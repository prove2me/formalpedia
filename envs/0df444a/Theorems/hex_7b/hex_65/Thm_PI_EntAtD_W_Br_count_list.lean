-- Prove2me | Theorems.hex_7b.hex_65.Thm_PI_EntAtD_W_Br_count_list
-- name    : PI.EntAtD.W.Br.count_list
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:19.839258+00:00
-- url     : https://prove2.me/theorems/7b65da8c-d658-5961-a30a-32e69a41ae59
-- title:
--   Br: count list
-- statement:
--   The Br construction uses the count list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L415-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L415-L422

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
variable [DecidableEq H]

theorem PI.EntAtD.W.Br.count_list (n : H → ℕ) (s : H) :
    ((Finset.univ : Finset H).toList.flatMap fun t => List.replicate (n t) t).count s = n s := by sorry

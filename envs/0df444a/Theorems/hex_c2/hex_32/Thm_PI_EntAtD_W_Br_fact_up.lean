-- Prove2me | Theorems.hex_c2.hex_32.Thm_PI_EntAtD_W_Br_fact_up
-- name    : PI.EntAtD.W.Br.fact_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:23.109264+00:00
-- url     : https://prove2.me/theorems/c2323140-1530-5ef8-8794-05a42589ed69
-- title:
--   Br: fact up
-- statement:
--   The Br construction uses the fact up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L139-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L139-L157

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

theorem PI.EntAtD.W.Br.fact_up (k : ZV H N0 N1 →₀ ℕ) (t : H) (a : Fin N0) (b : Fin N1) :
    ∏ t' : H, ∏ a' : Fin N0, ∏ b' : Fin N1, ((up k t a b) ((true, t'), a', b')).factorial =
      (k (zT t a b) + 1) * ∏ t' : H, ∏ a' : Fin N0, ∏ b' : Fin N1, (k ((true, t'), a', b')).factorial := by sorry

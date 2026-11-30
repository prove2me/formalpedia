-- Prove2me | Theorems.hex_6d.hex_66.Thm_PI_EntAtD_W_Br_up_apply_true
-- name    : PI.EntAtD.W.Br.up_apply_true
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:09:59.365546+00:00
-- url     : https://prove2.me/theorems/6d66802c-62a1-5970-90c4-bd114bf15f01
-- title:
--   Br: up apply true
-- statement:
--   The Br construction uses the up apply true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L99-L103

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

theorem PI.EntAtD.W.Br.up_apply_true (κ : ZV H N0 N1 →₀ ℕ) (t : H) (a : Fin N0) (b : Fin N1) (t' : H) (a' : Fin N0)
    (b' : Fin N1) :
    up κ t a b ((true, t'), a', b') = κ ((true, t'), a', b') + if (t', a', b') = (t, a, b) then 1 else 0 := by sorry

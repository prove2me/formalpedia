-- Prove2me | Theorems.hex_89.hex_f1.Thm_PI_SelfDualLoc_W_spanTop_of
-- name    : PI.SelfDualLoc.W.spanTop_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:23:51.88997+00:00
-- url     : https://prove2.me/theorems/89f1288f-1646-46a5-af24-77feb329f30c
-- title:
--   W: span Top of
-- statement:
--   The W construction uses the span Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SelfDualLocalBasis/HvecApply.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SelfDualLocalBasis/HvecApply.lean#L24-L54

import Mathlib
import Definitions.hex_46.hex_c5.Def_Formalism_PeriodIntegrals_SelfDualLoc
import Definitions.hex_1f.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualLocalBasis_DualBasis
import Definitions.hex_82.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualLocalBasis_HformSumRight
import Definitions.hex_68.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualLocalBasis_HvecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open PI PI.SelfDualLoc PI.SelfDualLoc.W
open PI.SelfDualLoc

theorem PI.SelfDualLoc.W.spanTop_of (hN : Nondeg) : SpanTop := by sorry

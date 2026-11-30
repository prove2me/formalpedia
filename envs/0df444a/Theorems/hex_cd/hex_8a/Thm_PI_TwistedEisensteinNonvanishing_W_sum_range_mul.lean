-- Prove2me | Theorems.hex_cd.hex_8a.Thm_PI_TwistedEisensteinNonvanishing_W_sum_range_mul
-- name    : PI.TwistedEisensteinNonvanishing.W.sum_range_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:29:04.738072+00:00
-- url     : https://prove2.me/theorems/cd8a964b-5e20-533a-b0ab-e9c0ee5bd45a
-- title:
--   W: sum range mul
-- statement:
--   The W construction uses the sum range mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/WeightedSumScaling.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/WeightedSumScaling.lean#L29-L31

import Definitions.hex_3b.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_IaDivDown
import Definitions.hex_c9.hex_5a.Def_Lemmata_PeriodicFunctions_PeriodicApplyMulAdd
import Definitions.hex_59.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_WeightedSumScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open PI PI.TwistedEisensteinNonvanishing PI.TwistedEisensteinNonvanishing.W
open Loc LocE
variable {K : Type} [Field K]

theorem PI.TwistedEisensteinNonvanishing.W.sum_range_mul (M m : ℕ) (g : ℕ → K) (hg : ∀ i, g (i + M) = g i) :
    ∑ i ∈ Finset.range (M * m), g i = (m : K) * ∑ i ∈ Finset.range M, g i := by sorry

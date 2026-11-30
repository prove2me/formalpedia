-- Prove2me | Theorems.hex_d4.hex_75.Thm_PoleLengthBounds_sum_mon_le
-- name    : PoleLengthBounds.sum_mon_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:32.774856+00:00
-- url     : https://prove2.me/theorems/d4759129-2afb-5fe7-8e56-417cf7fb1f43
-- title:
--   Pole Length Bounds: sum mon le
-- statement:
--   The Pole Length Bounds construction uses the sum mon le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/LenBaseOf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/LenBaseOf.lean#L9-L17

import Definitions.hex_b9.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_MonoCount
import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds

theorem PoleLengthBounds.sum_mon_le (hM : MonoCount) (D : D7) (j T n : ℕ) :
    ∑ k ∈ Finset.range (a0 D j T), (mon D j k).card * n ≤ Nat.choose (T - 1) (WeightFamilies.dimY D j) * n := by sorry

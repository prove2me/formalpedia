-- Prove2me | Theorems.hex_6d.hex_38.Thm_PI_PoleLengthCount_ordV_shift
-- name    : PI.PoleLengthCount.ordV_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:16:21.08821+00:00
-- url     : https://prove2.me/theorems/6d38b784-6798-50c8-bd90-6f774bc79d4c
-- title:
--   Pole Length Count: ord V shift
-- statement:
--   The Pole Length Count construction uses the ord V shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/Assemble.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/Assemble.lean#L166-L173

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_b9.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_FiltOk
import Definitions.hex_74.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Assemble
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
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.ordV_shift (t : WithTop ℤ) (c m : ℤ) (h : ((-m : ℤ) : WithTop ℤ) ≤ t + (c : WithTop ℤ)) :
    0 ≤ t + ((c + m : ℤ) : WithTop ℤ) := by sorry

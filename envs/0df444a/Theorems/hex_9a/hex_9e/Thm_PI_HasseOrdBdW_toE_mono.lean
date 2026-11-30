-- Prove2me | Theorems.hex_9a.hex_9e.Thm_PI_HasseOrdBdW_toE_mono
-- name    : PI.HasseOrdBdW.toE_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:40.462201+00:00
-- url     : https://prove2.me/theorems/9a9ef128-bb8a-5250-8d51-38a830daf581
-- title:
--   Hasse Ord Bd W: to E mono
-- statement:
--   The Hasse Ord Bd W construction uses the to E mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/Development.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/Development.lean#L39-L47

import Definitions.hex_f2.hex_85.Def_Formalism_PeriodIntegrals_HasseOrdBd
import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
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
open PI PI.HasseOrdBdW

theorem PI.HasseOrdBdW.toE_mono {a b : WithTop ℤ} (h : a ≤ b) : toE a ≤ toE b := by sorry

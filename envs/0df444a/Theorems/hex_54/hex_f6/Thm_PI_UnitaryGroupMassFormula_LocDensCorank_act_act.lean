-- Prove2me | Theorems.hex_54.hex_f6.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_act_act
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.act_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:04.765383+00:00
-- url     : https://prove2.me/theorems/54f6fed3-1b03-52b3-b1d8-c3916340b445
-- title:
--   Loc Dens Corank: act act
-- statement:
--   The Loc Dens Corank construction uses the act act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L18-L24

import Mathlib
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S

theorem PI.UnitaryGroupMassFormula.LocDensCorank.act_act {R N ι : Type} [CommRing R] [AddCommGroup N] [Module R N] [Fintype ι]
    (P Q : Matrix ι ι R) (v : ι → N) : act Q (act P v) = act (P * Q) v := by sorry

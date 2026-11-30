-- Prove2me | Theorems.hex_ab.hex_79.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_act_map
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.act_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:29.501065+00:00
-- url     : https://prove2.me/theorems/ab793121-064e-56c2-853e-7d5b17ffb09f
-- title:
--   Loc Dens Corank: act map
-- statement:
--   The Loc Dens Corank construction uses the act map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L31-L35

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

theorem PI.UnitaryGroupMassFormula.LocDensCorank.act_map {R N N' ι : Type} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] [Fintype ι] (f : N →ₗ[R] N') (P : Matrix ι ι R) (v : ι → N) :
    (fun a => f (act P v a)) = act P (fun a => f (v a)) := by sorry

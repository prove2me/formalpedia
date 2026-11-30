-- Prove2me | Theorems.hex_d6.hex_0b.Thm_PI_UnitaryGroupMassFormula_CntFormula_fl_inj
-- name    : PI.UnitaryGroupMassFormula.CntFormula.fl_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:12:19.001929+00:00
-- url     : https://prove2.me/theorems/d60b9a45-54c9-460e-b5ef-c1acd739777a
-- title:
--   Cnt Formula: fl inj
-- statement:
--   The Cnt Formula construction uses the fl inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LocalDensityIntegral.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LocalDensityIntegral.lean#L11-L19

import Mathlib
import Definitions.hex_27.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlCoeMul
import Definitions.hex_c9.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalDensityIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S
open ValuativeRel

theorem PI.UnitaryGroupMassFormula.CntFormula.fl_inj {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E]
    [Algebra F E] [TopologicalSpace E] (L : Loc.LocE F E) : Function.Injective (algebraMap F E) := by sorry

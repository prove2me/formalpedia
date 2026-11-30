-- Prove2me | Theorems.hex_8b.hex_62.Thm_PI_UnitaryGroupMassFormula_CntFormula_gS_ne
-- name    : PI.UnitaryGroupMassFormula.CntFormula.gS_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:17.584424+00:00
-- url     : https://prove2.me/theorems/8b62d2df-fd58-5fd6-86f2-7a3821067dc9
-- title:
--   Cnt Formula: g S ne
-- statement:
--   The Cnt Formula construction uses the g S ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRGa.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRGa.lean#L15-L19

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GzNeOfTotPos
import Definitions.hex_80.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRGa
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem PI.UnitaryGroupMassFormula.CntFormula.gS_ne : (Lat.gS D : ℚ) ≠ 0 := by sorry

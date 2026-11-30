-- Prove2me | Theorems.hex_7c.hex_9c.Thm_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.densAtGood_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:02:59.01186+00:00
-- url     : https://prove2.me/theorems/7c9c22f9-6f51-50b8-a3ad-f4a74dca22ae
-- title:
--   Cnt Formula: dens At Good of
-- statement:
--   The Cnt Formula construction uses the dens At Good of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensAtGoodOf.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensAtGoodOf.lean#L108-L109

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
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

theorem PI.UnitaryGroupMassFormula.CntFormula.densAtGood_of (h : LocDens) : DensAtGood := by sorry

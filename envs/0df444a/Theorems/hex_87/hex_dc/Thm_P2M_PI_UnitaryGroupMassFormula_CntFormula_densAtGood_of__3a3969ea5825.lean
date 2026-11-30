-- Prove2me | Theorems.hex_87.hex_dc.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of__3a3969ea5825
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of__3a3969ea5825
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:15.259516+00:00
-- url     : https://prove2.me/theorems/87dc45f6-31d5-5a8c-8e89-9876b17e658e
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula dens At Good of  3a3969ea5825: P2 M PI Unitary Group Mass Formula Cnt Formula dens At Good of  3a3969ea5825
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula dens At Good of  3a3969ea5825 construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula dens At Good of  3a3969ea5825 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensAtGoodOf.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensAtGoodOf.lean#L111-L112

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

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of__3a3969ea5825 (h0 : ETwo) (hS : LocDensSplit) (hF : LocDensField) : DensAtGood := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«densAtGood_of'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of__3a3969ea5825

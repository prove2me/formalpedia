-- Prove2me | Theorems.hex_59.hex_af.Thm_PI_SupportDatumW_supportVecAll_of
-- name    : PI.SupportDatumW.supportVecAll_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:26.242133+00:00
-- url     : https://prove2.me/theorems/59af5c1f-2a49-545c-a956-f0c515222745
-- title:
--   Support Datum W: support Vec All of
-- statement:
--   The Support Datum W construction uses the support Vec All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Development.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Development.lean#L116-L117

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_e6.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.supportVecAll_of (hL : LocStep) (hT : TopNe) : PI.SupportParts.SupportVecAll := by sorry

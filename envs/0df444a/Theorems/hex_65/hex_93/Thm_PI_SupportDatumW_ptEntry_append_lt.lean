-- Prove2me | Theorems.hex_65.hex_93.Thm_PI_SupportDatumW_ptEntry_append_lt
-- name    : PI.SupportDatumW.ptEntry_append_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:00.391064+00:00
-- url     : https://prove2.me/theorems/65937b5e-7ebf-53bd-9a35-943bfe0b148b
-- title:
--   Support Datum W: pt Entry append lt
-- statement:
--   The Support Datum W construction uses the pt Entry append lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean#L87-L96

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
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

theorem PI.SupportDatumW.ptEntry_append_lt {K : Type} [Zero K] (head tail : List (K × ℕ)) (a b : ℕ)
    (ha : a < (head.map Prod.snd).sum) (hb : b < (head.map Prod.snd).sum) :
    ptEntry (head ++ tail) a b = ptEntry head a b := by sorry

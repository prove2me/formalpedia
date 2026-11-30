-- Prove2me | Theorems.hex_4f.hex_8c.Thm_PI_SupportDatumW_ptEntry_append_ge
-- name    : PI.SupportDatumW.ptEntry_append_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:59.992239+00:00
-- url     : https://prove2.me/theorems/4f8c2fcc-55ad-5780-8c90-5f7dc0489940
-- title:
--   Support Datum W: pt Entry append ge
-- statement:
--   The Support Datum W construction uses the pt Entry append ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean#L98-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean#L98-L116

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

theorem PI.SupportDatumW.ptEntry_append_ge {K : Type} [Zero K] (head tail : List (K × ℕ)) (a b : ℕ)
    (ha : (head.map Prod.snd).sum ≤ a) :
    ptEntry (head ++ tail) a b =
      if (head.map Prod.snd).sum ≤ b then
        ptEntry tail (a - (head.map Prod.snd).sum) (b - (head.map Prod.snd).sum) else 0 := by sorry

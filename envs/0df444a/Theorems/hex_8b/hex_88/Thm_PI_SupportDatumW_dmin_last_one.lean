-- Prove2me | Theorems.hex_8b.hex_88.Thm_PI_SupportDatumW_dmin_last_one
-- name    : PI.SupportDatumW.dmin_last_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:58.335858+00:00
-- url     : https://prove2.me/theorems/8b88f251-be3b-5a1b-a87a-82ef20be75f8
-- title:
--   Support Datum W: dmin last one
-- statement:
--   The Support Datum W construction uses the dmin last one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean#L139-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean#L139-L151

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

theorem PI.SupportDatumW.dmin_last_one (D : Formalism.BasicNotions.D7) (w : Point D.host.E (D.R.rS + 1))
    (head : List (D.host.E × ℕ)) (t : D.host.E) (h : w.1 = head ++ [(t, 1)]) :
    Dmin w D.R.rS = blkDet head := by sorry

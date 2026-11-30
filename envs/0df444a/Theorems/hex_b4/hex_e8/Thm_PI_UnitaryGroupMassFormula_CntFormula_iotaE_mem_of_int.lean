-- Prove2me | Theorems.hex_b4.hex_e8.Thm_PI_UnitaryGroupMassFormula_CntFormula_iotaE_mem_of_int
-- name    : PI.UnitaryGroupMassFormula.CntFormula.iotaE_mem_of_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:10.278191+00:00
-- url     : https://prove2.me/theorems/b4e8922c-bfed-56b6-acea-c2b7c3a09b59
-- title:
--   Cnt Formula: iota E mem of int
-- statement:
--   The Cnt Formula construction uses the iota E mem of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodREp.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodREp.lean#L48-L51

import Mathlib
import Definitions.hex_f4.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
import Definitions.hex_5f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodREp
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

theorem PI.UnitaryGroupMassFormula.CntFormula.iotaE_mem_of_int (D : Formalism.BasicNotions.D7) (p : PlF D) {w : D.host.E} (hw : IsIntegral ℤ w) :
    (D.s.atP p).ιE w ∈ (D.s.atP p).O := by sorry

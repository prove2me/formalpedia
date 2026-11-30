-- Prove2me | Theorems.hex_5e.hex_d2.Thm_PI_UnitaryGroupMassFormula_CntFormula_pW_sum
-- name    : PI.UnitaryGroupMassFormula.CntFormula.pW_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:09.259541+00:00
-- url     : https://prove2.me/theorems/5ed28dfc-8b71-5cb3-910f-1e82caf6a297
-- title:
--   Cnt Formula: p W sum
-- statement:
--   The Cnt Formula construction uses the p W sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/EichLApply.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/EichLApply.lean#L48-L49

import Mathlib
import Definitions.hex_e8.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFin
import Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
import Definitions.hex_35.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichLApply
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.pW_sum (D : Formalism.BasicNotions.D7) {ι : Type} (s : Finset ι) (v : ι → (VS D).V) :
    pW D (∑ i ∈ s, v i) = ∑ i ∈ s, pW D (v i) := by sorry

-- Prove2me | Theorems.hex_ac.hex_e5.Thm_PI_UnitaryGroupMassFormula_CntFormula_hT_sum_right
-- name    : PI.UnitaryGroupMassFormula.CntFormula.hT_sum_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:36.596193+00:00
-- url     : https://prove2.me/theorems/ace5e062-5687-5558-904d-65651e9d3142
-- title:
--   Cnt Formula: h T sum right
-- statement:
--   The Cnt Formula construction uses the h T sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepFin.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepFin.lean#L19-L23

import Mathlib
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
import Definitions.hex_e8.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFin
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

theorem PI.UnitaryGroupMassFormula.CntFormula.hT_sum_right (D : Formalism.BasicNotions.D7) {ι : Type} (s : Finset ι) (c : ι → D.host.E) (e : ι → (VS D).V)
    (v : (VS D).V) : (VS D).hT v (∑ a ∈ s, c a • e a) = ∑ a ∈ s, c a * (VS D).hT v (e a) := by sorry

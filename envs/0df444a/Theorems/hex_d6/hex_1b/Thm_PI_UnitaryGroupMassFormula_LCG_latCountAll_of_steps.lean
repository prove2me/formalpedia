-- Prove2me | Theorems.hex_d6.hex_1b.Thm_PI_UnitaryGroupMassFormula_LCG_latCountAll_of_steps
-- name    : PI.UnitaryGroupMassFormula.LCG.latCountAll_of_steps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:41:23.417219+00:00
-- url     : https://prove2.me/theorems/d61b5434-ee36-4cc7-9438-8c8e565d7bff
-- title:
--   LCG: lat Count All of steps
-- statement:
--   The LCG construction uses the lat Count All of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/Assemble.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/Assemble.lean#L20-L24

import Mathlib
import Definitions.hex_3e.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_LatCountAllOf
import Definitions.hex_6d.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_SublatticeOfLattice
import Definitions.hex_41.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_LatticeIsDiscreteGroup
import Definitions.hex_4d.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeSizeContinuity_NormProd
import Definitions.hex_56.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeSizeContinuity_DetMono
import Definitions.hex_8b.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_BoxBound
import Definitions.hex_f0.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_PackLem
import Definitions.hex_6d.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_ArchIneq
import Definitions.hex_b1.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_DualIncl
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_Choose
import Definitions.hex_78.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_ArchPlace
import Definitions.hex_0d.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDefs
import Definitions.hex_7f.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDual
import Definitions.hex_33.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LCG

theorem PI.UnitaryGroupMassFormula.LCG.latCountAll_of_steps (hB : BoxBound) (hP : PackLem) (hD : DualIncl) (hCh : Choose) (hA : ArchIneq)
    (hAP : ArchPlaceOf) (hI : IndexIneq) : PI.LatCountG.LatCountAll := by sorry

-- Prove2me | Theorems.hex_96.hex_21.Thm_MassDataIdxSteps_imA_gOth_not_dvd
-- name    : MassDataIdxSteps.imA_gOth_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:35:54.536825+00:00
-- url     : https://prove2.me/theorems/96219d3a-418c-5ffa-ae84-0e540e9fc5d2
-- title:
--   Mass Data Idx Steps: im A g Oth not dvd
-- statement:
--   The Mass Data Idx Steps construction uses the im A g Oth not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAGOthNotDvd.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAGOthNotDvd.lean#L30-L39

import Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
import Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)

theorem MassDataIdxSteps.imA_gOth_not_dvd (p : TypX X) : ¬ gOf p ∣ gOth X p := by sorry

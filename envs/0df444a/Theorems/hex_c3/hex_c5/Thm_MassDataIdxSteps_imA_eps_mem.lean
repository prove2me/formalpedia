-- Prove2me | Theorems.hex_c3.hex_c5.Thm_MassDataIdxSteps_imA_eps_mem
-- name    : MassDataIdxSteps.imA_eps_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:48:55.049292+00:00
-- url     : https://prove2.me/theorems/c3c58aee-f811-4e57-a761-d824cbad1f96
-- title:
--   Mass Data Idx Steps: im A eps mem
-- statement:
--   The Mass Data Idx Steps construction uses the im A eps mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAInModPSplit.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAInModPSplit.lean#L30-L30

import Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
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
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)

theorem MassDataIdxSteps.imA_eps_mem (p : TypX X) : epsP X p ∈ OEp X p := by sorry

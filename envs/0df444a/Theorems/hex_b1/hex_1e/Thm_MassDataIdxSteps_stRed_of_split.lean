-- Prove2me | Theorems.hex_b1.hex_1e.Thm_MassDataIdxSteps_stRed_of_split
-- name    : MassDataIdxSteps.stRed_of_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:41.985532+00:00
-- url     : https://prove2.me/theorems/b11ef04b-2d38-5dd5-aabe-7260ec8b3302
-- title:
--   Mass Data Idx Steps: st Red of split
-- statement:
--   The Mass Data Idx Steps construction uses the st Red of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/StRedOfSplit.lean#L28-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/StRedOfSplit.lean#L28-L81

import Mathlib
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
variable {D : D7} (X : HidaSetting D)

theorem MassDataIdxSteps.stRed_of_split (p : TypX X) (hR : StResZ X p) (hL : StLatGL X p) : StRed X p := by sorry

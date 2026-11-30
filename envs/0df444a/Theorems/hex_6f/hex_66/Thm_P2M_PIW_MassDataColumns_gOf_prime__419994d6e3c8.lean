-- Prove2me | Theorems.hex_6f.hex_66.Thm_P2M_PIW_MassDataColumns_gOf_prime__419994d6e3c8
-- name    : P2M_PIW_MassDataColumns_gOf_prime__419994d6e3c8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:42.148451+00:00
-- url     : https://prove2.me/theorems/6f66aa1b-368c-55de-8936-e94be4a882de
-- title:
--   P2 M PIW Mass Data Columns g Of prime  419994d6e3c8: P2 M PIW Mass Data Columns g Of prime  419994d6e3c8
-- statement:
--   The P2 M PIW Mass Data Columns g Of prime  419994d6e3c8 construction uses the P2 M PIW Mass Data Columns g Of prime  419994d6e3c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxCount.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxCount.lean#L73-L77

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}

theorem P2M_PIW_MassDataColumns_gOf_prime__419994d6e3c8 (X : HidaSetting D) (p : TypX X) : (gOf p).Prime := by sorry

alias «PIW».«MassDataColumns».«gOf_prime'» := P2M_PIW_MassDataColumns_gOf_prime__419994d6e3c8

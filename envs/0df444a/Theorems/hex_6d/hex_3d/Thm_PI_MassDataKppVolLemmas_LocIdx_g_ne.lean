-- Prove2me | Theorems.hex_6d.hex_3d.Thm_PI_MassDataKppVolLemmas_LocIdx_g_ne
-- name    : PI.MassDataKppVolLemmas.LocIdx_g_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:46:06.324623+00:00
-- url     : https://prove2.me/theorems/6d3dc4d5-c32e-5b6c-84c8-6a774754ff6d
-- title:
--   Mass Data Kpp Vol Lemmas: Loc Idx g ne
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc Idx g ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdx.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdx.lean#L45-L47

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem PI.MassDataKppVolLemmas.LocIdx_g_ne : X.B.g ≠ 0 := by sorry

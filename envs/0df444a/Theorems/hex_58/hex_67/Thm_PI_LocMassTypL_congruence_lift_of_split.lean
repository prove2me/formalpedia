-- Prove2me | Theorems.hex_58.hex_67.Thm_PI_LocMassTypL_congruence_lift_of_split
-- name    : PI.LocMassTypL.congruence_lift_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:22.762724+00:00
-- url     : https://prove2.me/theorems/586755f9-8aa0-5d1b-9f5c-0bb9b3b6bcfb
-- title:
--   Loc Mass Typ L: congruence lift of split
-- statement:
--   The Loc Mass Typ L construction uses the congruence lift of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/CongruenceLiftOfBasis.lean#L291-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/CongruenceLiftOfBasis.lean#L291-L296

import Definitions.hex_46.hex_a4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WCoreG
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Definitions.hex_16.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_CongruenceLiftOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct

theorem PI.LocMassTypL.congruence_lift_of_split (hS : SplitR) : CongruenceSubgroupLift := by sorry

-- Prove2me | Theorems.hex_5a.hex_59.Thm_Formalism_L2_SG_Pf_AllRowsKpp_levelSubgroup_relIndex_eq
-- name    : Formalism.L2.SG.Pf.AllRowsKpp.levelSubgroup_relIndex_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:02:14.895876+00:00
-- url     : https://prove2.me/theorems/5a59802f-6e66-5a72-a126-b4e48f29d37f
-- title:
--   All Rows Kpp: level Subgroup rel Index eq
-- statement:
--   The All Rows Kpp construction uses the level Subgroup rel Index eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L193-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L193-L235

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
variable {X}

theorem Formalism.L2.SG.Pf.AllRowsKpp.levelSubgroup_relIndex_eq (hS : Function.Surjective (rhoX X)) :
    (KgSub X).relIndex (concreteLevelAdelicSubset X) = cJ D (D.host.g 0) ^ D.R.f * cJ D (D.host.g 1) ^ D.R.f := by sorry

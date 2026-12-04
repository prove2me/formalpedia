-- Prove2me | Theorems.hex_ba.hex_c3.Thm_P2M_Formalism_L2_SG_Pf_fullExists_of__bac6e6044a4d
-- name    : P2M_Formalism_L2_SG_Pf_fullExists_of__bac6e6044a4d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:01:14.552759+00:00
-- url     : https://prove2.me/theorems/bac36280-7640-5009-96e4-c0574dd85205
-- title:
--   P2 M Formalism L2 SG Pf full Exists of  bac6e6044a4d: P2 M Formalism L2 SG Pf full Exists of  bac6e6044a4d
-- statement:
--   The P2 M Formalism L2 SG Pf full Exists of  bac6e6044a4d construction uses the P2 M Formalism L2 SG Pf full Exists of  bac6e6044a4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FullExists.lean#L518-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FullExists.lean#L518-L519

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_fullExists_of__bac6e6044a4d (h1 : TRExistsC) (hR : RowStepsC') (h3 : FundNC) (h4 : LocC) : FullExists := by sorry

alias «Formalism».«L2».«SG».«Pf».«fullExists_of'» := P2M_Formalism_L2_SG_Pf_fullExists_of__bac6e6044a4d

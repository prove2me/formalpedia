-- Prove2me | Theorems.hex_4e.hex_d4.Thm_Formalism_L2_SG_Pf_MassDataX_nfinU_of_tf
-- name    : Formalism.L2.SG.Pf.MassDataX.nfinU_of_tf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:46.656911+00:00
-- url     : https://prove2.me/theorems/4ed43092-79d0-58cf-9e78-969f885e7c27
-- title:
--   Mass Data X: nfin U of tf
-- statement:
--   The Mass Data X construction uses the nfin U of tf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXSA.lean#L78-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXSA.lean#L78-L119

import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_b2.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NRatBridgeHolds
import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Definitions.hex_2f.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OpenCompact
import Definitions.hex_52.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MemSpanRIffSplit
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_9e.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDensePf
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_21.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets PI.MassDataKppVolLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX

theorem Formalism.L2.SG.Pf.MassDataX.nfinU_of_tf {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (y : X.B.I.Gf)
    (h : tf X.B.I hb y ∈ Nsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) : y ∈ X.NfinU u := by sorry

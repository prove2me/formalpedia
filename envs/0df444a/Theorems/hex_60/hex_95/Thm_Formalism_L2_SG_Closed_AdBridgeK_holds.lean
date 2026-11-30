-- Prove2me | Theorems.hex_60.hex_95.Thm_Formalism_L2_SG_Closed_AdBridgeK_holds
-- name    : Formalism.L2.SG.Closed.AdBridgeK_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:31:06.093991+00:00
-- url     : https://prove2.me/theorems/609588cc-b839-4819-97bd-f139a7d276e3
-- title:
--   Closed: Ad Bridge K holds
-- statement:
--   The Closed construction uses the Ad Bridge K holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/AdelicIsomorphismStatement.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/AdelicIsomorphismStatement.lean#L19-L19

import Definitions.hex_92.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_AdBridge
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Mathlib
import Definitions.hex_ce.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantAlgebraComparison_JRMapTheta
import Definitions.hex_88.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantAlgebraComparison_ExistsNotMemRange
import Definitions.hex_d8.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_ContinuousOfHAInf
import Definitions.hex_49.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFinInv
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_dc.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeMaxCpt
import Definitions.hex_08.hex_11.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeRatPts
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.AdBridgeK_holds (I : Formalism.MainNotions.S.AutInst) : Formalism.L2.SG.AdBridge.AdBridgeK I := by sorry

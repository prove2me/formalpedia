-- Prove2me | Theorems.hex_b0.hex_6f.Thm_Formalism_L2_S_S7_FundamentalDomainSubgroups_FundInfExists_holds
-- name    : Formalism.L2.S.S7.FundamentalDomainSubgroups.FundInfExists_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:58:14.124701+00:00
-- url     : https://prove2.me/theorems/b06f4919-f4c9-55e0-9056-7c1d475c21ab
-- title:
--   Fundamental Domain Subgroups: Fund Inf Exists holds
-- statement:
--   The Fundamental Domain Subgroups construction uses the Fund Inf Exists holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/FundamentalDomainSubgroups.lean#L100-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/FundamentalDomainSubgroups.lean#L100-L114

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_66.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_FundamentalDomainSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Formalism.MainNotions.FundamentalDomainUnfolding
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.FundamentalDomainSubgroups
variable (I : AutInst)

theorem Formalism.L2.S.S7.FundamentalDomainSubgroups.FundInfExists_holds : FundInfExists := by sorry

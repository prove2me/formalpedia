-- Prove2me | Theorems.hex_da.hex_10.Thm_Formalism_L2_S_S7_FundamentalDomainSubgroups_eq_one_of_fst
-- name    : Formalism.L2.S.S7.FundamentalDomainSubgroups.eq_one_of_fst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:59:01.793527+00:00
-- url     : https://prove2.me/theorems/da1095ad-ecc5-5d24-aa23-bf587c7d86f9
-- title:
--   Fundamental Domain Subgroups: eq one of fst
-- statement:
--   The Fundamental Domain Subgroups construction uses the eq one of fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/FundamentalDomainSubgroups.lean#L39-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/FundamentalDomainSubgroups.lean#L39-L67

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_66.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_FundamentalDomainSubgroups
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
open MeasureTheory Set Topology Formalism.MainNotions.S Formalism.MainNotions.FundamentalDomainUnfolding
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.FundamentalDomainSubgroups
variable (I : AutInst)

theorem Formalism.L2.S.S7.FundamentalDomainSubgroups.eq_one_of_fst (γ : I.GA) (hγ : γ ∈ I.GFset) (h1 : γ.1 = 1) : γ = 1 := by sorry

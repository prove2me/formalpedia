-- Prove2me | Theorems.hex_66.hex_98.Thm_GlobalTheory_T_clusterDepthAtPrime_eq_leastPowerDepth
-- name    : GlobalTheory.T.clusterDepthAtPrime_eq_leastPowerDepth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:18:46.258398+00:00
-- url     : https://prove2.me/theorems/66983ba2-5d55-5486-90d8-0d86d50f5470
-- title:
--   T: cluster Depth At Prime eq least Power Depth
-- statement:
--   The T construction uses the cluster Depth At Prime eq least Power Depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParametersClusterDepthAtPrimeEqLeastPowerDepthStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParametersClusterDepthAtPrimeEqLeastPowerDepthStatement.lean#L9-L10

import Mathlib
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClusterDepthAtPrimeEqLeastPowerDepth
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_e0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersClusterDepthAtPrimeEqLeastPowerDepthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.clusterDepthAtPrime_eq_leastPowerDepth : ∀ {D : D7} (L : SizeData₂ D) (l : ℕ), 11 ≤ l → (l : ℝ) < LevelStarExponents.lA L → jA L l = depth L l := by sorry

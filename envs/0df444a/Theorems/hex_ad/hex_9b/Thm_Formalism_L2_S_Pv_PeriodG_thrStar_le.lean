-- Prove2me | Theorems.hex_ad.hex_9b.Thm_Formalism_L2_S_Pv_PeriodG_thrStar_le
-- name    : Formalism.L2.S.Pv.PeriodG.thrStar_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:14:28.339561+00:00
-- url     : https://prove2.me/theorems/ad9ba7f5-76c2-54be-98b9-94ba31f03553
-- title:
--   Period G: thr Star le
-- statement:
--   The Period G construction uses the thr Star le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/PeriodG.lean#L166-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/PeriodG.lean#L166-L193

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.PeriodG
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
variable {k r : ℕ}

theorem Formalism.L2.S.Pv.PeriodG.thrStar_le {n : ℕ} (ε : Fin n → Bool) :
    ReciprocityTheory.ChartRestriction.DS.thrStar ε ≤ (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 8 := by sorry

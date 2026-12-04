-- Prove2me | Theorems.hex_d3.hex_99.Thm_Formalism_MainNotions_BesselDiscreteSeries_fdegUniq_of_gap
-- name    : Formalism.MainNotions.BesselDiscreteSeries.fdegUniq_of_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:28:32.756758+00:00
-- url     : https://prove2.me/theorems/d39952a0-60a5-5aef-908c-67b8ee15dbf8
-- title:
--   Bessel Discrete Series: fdeg Uniq of gap
-- statement:
--   The Bessel Discrete Series construction uses the fdeg Uniq of gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/FdegUniqG.lean#L65-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/FdegUniqG.lean#L65-L99

import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_be.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_FdegUniqG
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open Formalism.BasicNotions.Examples₂ Formalism.MainNotions.S

theorem Formalism.MainNotions.BesselDiscreteSeries.fdegUniq_of_gap (R : Formalism.BasicNotions.Ranks) (P : Formalism.BasicNotions.HCParam R) (h : ℝ)
    (hp : 1 ≤ ReciprocityTheory.ChartRestriction.DS.pOf (epsSH R)) (hq : 1 ≤ ReciprocityTheory.ChartRestriction.DS.qOf (epsSH R))
    (hgap : Formalism.QuantumDeterminants.GapAtLeast (epsSH R) (lamSH R P) h)
    (hh : ReciprocityTheory.ChartRestriction.DS.thrStar (epsSH R) + 1 < h) :
    FdegUniq R P := by sorry

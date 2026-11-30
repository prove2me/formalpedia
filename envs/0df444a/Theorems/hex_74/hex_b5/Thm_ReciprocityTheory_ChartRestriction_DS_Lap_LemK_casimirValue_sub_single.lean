-- Prove2me | Theorems.hex_74.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_casimirValue_sub_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.casimirValue_sub_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:42:00.205638+00:00
-- url     : https://prove2.me/theorems/74b55a0a-dbac-5486-8c96-cf7db7bafe01
-- title:
--   Lem K: casimir Value sub single
-- statement:
--   The Lem K construction uses the casimir Value sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirValueSubSingle.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirValueSubSingle.lean#L20-L26

import Definitions.hex_ae.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference
import Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
import Definitions.hex_b9.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SingleSmulFin
import Definitions.hex_f2.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DualKTypeOfStandardKType
import Definitions.hex_8c.hex_97.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2Vd
import Definitions.hex_19.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SchmidCas
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9f.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirValueSubSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.casimirValue_sub_single {n : ℕ} (lam : Fin n → ℝ) (s : Fin n) :
    casVal (lam - Pi.single s 1) = casVal lam + n + 2 * thVd lam s := by sorry

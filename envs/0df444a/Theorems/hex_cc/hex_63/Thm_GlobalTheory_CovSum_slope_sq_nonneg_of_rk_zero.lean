-- Prove2me | Theorems.hex_cc.hex_63.Thm_GlobalTheory_CovSum_slope_sq_nonneg_of_rk_zero
-- name    : GlobalTheory.CovSum.slope_sq_nonneg_of_rk_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:35:37.028014+00:00
-- url     : https://prove2.me/theorems/cc639afa-e9b3-5cf7-9cdc-79d64b9648b0
-- title:
--   Cov Sum: slope sq nonneg of rk zero
-- statement:
--   The Cov Sum construction uses the slope sq nonneg of rk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumComponentDegreesDivLeLatticeSlope.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumComponentDegreesDivLeLatticeSlope.lean#L38-L51

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentDegreesSumLeTotalDegreeStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_15.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumComponentDegreesDivLeLatticeSlope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovSum

theorem GlobalTheory.CovSum.slope_sq_nonneg_of_rk_zero {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V) (hL : L.FG)
    (h0 : Formalism.HN.rkK L = 0) (hK : Real.log 2 ≤ Formalism.HN.logDisc K / (Module.finrank ℚ K : ℝ)) : 0 ≤ slope_sq N L := by sorry

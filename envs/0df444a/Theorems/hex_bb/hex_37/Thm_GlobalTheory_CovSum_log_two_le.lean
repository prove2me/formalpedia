-- Prove2me | Theorems.hex_bb.hex_37.Thm_GlobalTheory_CovSum_log_two_le
-- name    : GlobalTheory.CovSum.log_two_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:20.150241+00:00
-- url     : https://prove2.me/theorems/bb37aee8-a669-50b5-9ecf-0a73857ea805
-- title:
--   Cov Sum: log two le
-- statement:
--   The Cov Sum construction uses the log two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumComponentDegreesDivLeLatticeSlope.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumComponentDegreesDivLeLatticeSlope.lean#L28-L36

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

theorem GlobalTheory.CovSum.log_two_le (D : D7) (K : Type) [Field K] [NumberField K] (φ : D.host.E →+* K) :
    Real.log 2 ≤ Formalism.HN.logDisc K / (Module.finrank ℚ K : ℝ) := by sorry

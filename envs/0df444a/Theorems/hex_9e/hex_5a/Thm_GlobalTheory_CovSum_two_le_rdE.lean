-- Prove2me | Theorems.hex_9e.hex_5a.Thm_GlobalTheory_CovSum_two_le_rdE
-- name    : GlobalTheory.CovSum.two_le_rdE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:25.522101+00:00
-- url     : https://prove2.me/theorems/9e5a0339-8010-56de-9ca2-84295cd405c0
-- title:
--   Cov Sum: two le rd E
-- statement:
--   The Cov Sum construction uses the two le rd E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumComponentDegreesDivLeLatticeSlope.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumComponentDegreesDivLeLatticeSlope.lean#L15-L26

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentDegreesSumLeTotalDegreeStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_15.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumComponentDegreesDivLeLatticeSlope
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem GlobalTheory.CovSum.two_le_rdE (D : D7) : 2 ≤ D.host.rdE := by sorry

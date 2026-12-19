-- Prove2me | Theorems.hex_56.hex_7d.Thm_GlobalTheory_T_source_statement_of_slope
-- name    : GlobalTheory.T.source_statement_of_slope
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:45:51.989057+00:00
-- url     : https://prove2.me/theorems/567d284f-9406-5920-8748-7e2b33460ae0
-- title:
--   T: source statement of slope
-- statement:
--   The T construction uses the source statement of slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SourceStatementOfSlopeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SourceStatementOfSlopeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SourceStatementOfSlope
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_85.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SourceStatementOfSlopeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.source_statement_of_slope : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegSt → SlopeSt → SrcSt := by sorry

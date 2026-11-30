-- Prove2me | Theorems.hex_4f.hex_d9.Thm_GlobalTheory_T_uniform_integrability_statement_holds
-- name    : GlobalTheory.T.uniform_integrability_statement_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:58:33.261403+00:00
-- url     : https://prove2.me/theorems/4fd9895b-3cbe-51b7-8739-5c2d7fcfba3e
-- title:
--   T: uniform integrability statement holds
-- statement:
--   The T construction uses the uniform integrability statement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformIntegrabilityStatementHoldsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformIntegrabilityStatementHoldsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHolds
import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_4d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHoldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniform_integrability_statement_holds : UnifIntStatement := by sorry

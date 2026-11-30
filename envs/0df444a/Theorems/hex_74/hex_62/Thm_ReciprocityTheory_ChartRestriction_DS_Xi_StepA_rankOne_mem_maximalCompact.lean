-- Prove2me | Theorems.hex_74.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOne_mem_maximalCompact
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.StepA.rankOne_mem_maximalCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:14:24.676338+00:00
-- url     : https://prove2.me/theorems/746253e1-ee98-49f9-bc9f-8f5c5c223acf
-- title:
--   Step A: rank One mem maximal Compact
-- statement:
--   The Step A construction uses the rank One mem maximal Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/LastBasisZero.lean#L176-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/LastBasisZero.lean#L176-L195

import Definitions.hex_0c.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_Phi2
import Definitions.hex_a6.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LastBasisZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Xi.StepA.rankOne_mem_maximalCompact {k r' : ℕ} (hOSM : OneStepMem) {u : ℂ} (hu : ‖u‖ = 1) : w0 k r' u ∈ Kset k (1 + r') := by sorry

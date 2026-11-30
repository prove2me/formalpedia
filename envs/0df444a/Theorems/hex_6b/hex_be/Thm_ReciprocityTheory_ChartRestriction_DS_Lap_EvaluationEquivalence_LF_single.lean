-- Prove2me | Theorems.hex_6b.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_LF_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.LF_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:24:21.280393+00:00
-- url     : https://prove2.me/theorems/6bbe7b06-f297-5cb0-8663-a5d7248cf685
-- title:
--   Evaluation Equivalence: LF single
-- statement:
--   The Evaluation Equivalence construction uses the LF single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L57-L61

import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Definitions.hex_bd.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_LFSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.LF_single (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (a b : Fin (2 * r + k + 1)) (s : ℂ) :
    LF z c (Matrix.single a b s) =
      ∑ p, if a = eI k r p ∧ b = nxt k r p then c p * (kap k r z p * s) else 0 := by sorry

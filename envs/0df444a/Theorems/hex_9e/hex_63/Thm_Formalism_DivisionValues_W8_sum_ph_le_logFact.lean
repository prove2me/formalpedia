-- Prove2me | Theorems.hex_9e.hex_63.Thm_Formalism_DivisionValues_W8_sum_ph_le_logFact
-- name    : Formalism.DivisionValues.W8.sum_ph_le_logFact
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:22:37.76056+00:00
-- url     : https://prove2.me/theorems/9e6376ce-9beb-4524-88ec-36ebcf92c5c5
-- title:
--   W8: sum ph le log Fact
-- statement:
--   The W8 construction uses the sum ph le log Fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/YoungDiagramHook.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/YoungDiagramHook.lean#L156-L162

import Definitions.hex_e4.hex_99.Def_Formalism_QuotientMetricDivisors_TheoremDivIneqRows
import Definitions.hex_0d.hex_f8.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_SumInterlacedBoundFails
import Definitions.hex_ec.hex_1e.Def_Formalism_LogFactorialIndices_SubspaceIndexSigned
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_49.hex_7a.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_YoungDiagramHook
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.LatticeIndexTer (ph)
open Formalism.DivisionValues.W8

theorem Formalism.DivisionValues.W8.sum_ph_le_logFact {n : ℕ} (r : Fin n → ℕ) (sm : Multiset ℕ) :
    ∑ i, ph (r i : ℝ) ≤ logFactRows (Finset.univ.val.map r + sm) := by sorry

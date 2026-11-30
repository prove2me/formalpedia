-- Prove2me | Theorems.hex_71.hex_11.Thm_GlobalTheory_HarmRowDegree_sum_pad_rev
-- name    : GlobalTheory.HarmRowDegree.sum_pad_rev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:56:46.149226+00:00
-- url     : https://prove2.me/theorems/71116667-43e0-577a-9cdb-1d879dd97f30
-- title:
--   Harm Row Degree: sum pad rev
-- statement:
--   The Harm Row Degree construction uses the sum pad rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L34-L43

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique

theorem GlobalTheory.HarmRowDegree.sum_pad_rev {n q : ℕ} (f : Fin q → ℤ) (hf : ∀ i : Fin q, n ≤ i → f i = 0) :
    ∑ k : Fin n, (if h : n - 1 - (k : ℕ) < q then f ⟨n - 1 - k, h⟩ else 0) = ∑ k, f k := by sorry

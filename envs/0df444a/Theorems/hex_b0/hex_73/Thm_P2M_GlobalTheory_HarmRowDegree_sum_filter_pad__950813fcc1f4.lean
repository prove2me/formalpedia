-- Prove2me | Theorems.hex_b0.hex_73.Thm_P2M_GlobalTheory_HarmRowDegree_sum_filter_pad__950813fcc1f4
-- name    : P2M_GlobalTheory_HarmRowDegree_sum_filter_pad__950813fcc1f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:13.488386+00:00
-- url     : https://prove2.me/theorems/b073a654-8595-515b-99d7-535242d92878
-- title:
--   P2 M Global Theory Harm Row Degree sum filter pad  950813fcc1f4: P2 M Global Theory Harm Row Degree sum filter pad  950813fcc1f4
-- statement:
--   The P2 M Global Theory Harm Row Degree sum filter pad  950813fcc1f4 construction uses the P2 M Global Theory Harm Row Degree sum filter pad  950813fcc1f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L56-L61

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

theorem P2M_GlobalTheory_HarmRowDegree_sum_filter_pad__950813fcc1f4 {n p : ℕ} (a : Fin p → ℕ) (ha : ∀ i : Fin p, n ≤ i → a i = 0) (i : ℕ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < i),
      (if h : (k : ℕ) < p then (a ⟨k, h⟩ : ℤ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) < min n i), (a j : ℤ) := by sorry

alias «GlobalTheory».«HarmRowDegree».«sum_filter_pad'» := P2M_GlobalTheory_HarmRowDegree_sum_filter_pad__950813fcc1f4

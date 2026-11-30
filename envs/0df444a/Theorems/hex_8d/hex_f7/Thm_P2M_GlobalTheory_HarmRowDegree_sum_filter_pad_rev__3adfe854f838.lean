-- Prove2me | Theorems.hex_8d.hex_f7.Thm_P2M_GlobalTheory_HarmRowDegree_sum_filter_pad_rev__3adfe854f838
-- name    : P2M_GlobalTheory_HarmRowDegree_sum_filter_pad_rev__3adfe854f838
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:14.057505+00:00
-- url     : https://prove2.me/theorems/8df70c14-49b2-5c34-ab32-3920396f01be
-- title:
--   P2 M Global Theory Harm Row Degree sum filter pad rev  3adfe854f838: P2 M Global Theory Harm Row Degree sum filter pad rev  3adfe854f838
-- statement:
--   The P2 M Global Theory Harm Row Degree sum filter pad rev  3adfe854f838 construction uses the P2 M Global Theory Harm Row Degree sum filter pad rev  3adfe854f838 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L80-L86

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

theorem P2M_GlobalTheory_HarmRowDegree_sum_filter_pad_rev__3adfe854f838 {n q : ℕ} (b : Fin q → ℕ) (hb : ∀ i : Fin q, n ≤ i → b i = 0)
    (i : ℕ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (k : ℕ) < i),
      (if h : n - 1 - (k : ℕ) < q then (b ⟨n - 1 - k, h⟩ : ℤ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < n - i), (b j : ℤ) := by sorry

alias «GlobalTheory».«HarmRowDegree».«sum_filter_pad_rev'» := P2M_GlobalTheory_HarmRowDegree_sum_filter_pad_rev__3adfe854f838

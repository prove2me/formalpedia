-- Prove2me | Theorems.hex_d7.hex_ff.Thm_GeneralQPA_lemma_S5_29
-- name    : GeneralQPA.lemma_S5_29
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:59.406487+00:00
-- url     : https://prove2.me/theorems/d7ffe316-0447-5f73-87dc-800dda4efda0
-- title:
--   Lemma S5.29 — four-sided bounds for almost-telescopic products
-- statement:
--   Let $0=A_0<A_1\le\dots\le A_d$ and $0\le B_i\le A_i-A_{i-1}$ for $1\le i\le d$. Then
--
--   $$\frac{A_1-\sum_{i=1}^dB_i}{A_1}\le\frac{A_1-B_1}{A_1+\sum_{i=2}^dB_i}\le\prod_{i=1}^d\frac{A_i-B_i}{A_i}\le\frac{A_d-\sum_{i=1}^dB_i}{A_d}\le\frac{A_d-B_1}{A_d+\sum_{i=2}^dB_i}.$$
--
--   Differences from the source:
--   - encoding: A_0 = 0 and indices 1, …, d → A : Fin d → ℝ (0-based) with the virtual A_{−1} = 0 in the bound on B_0; reason: a relabelling
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.29, p. 57 (PDF 73)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.29 (Bounds for almost-telescopic products), PDF 73. For `0 = A_0 < A_1 ≤ ⋯ ≤ A_d` and
`0 ≤ B_i ≤ A_i − A_{i−1}`:
`(A_1 − ΣB)/A_1 ≤ (A_1 − B_1)/(A_1 + Σ_{i≥2}B_i) ≤ Π_i (A_i − B_i)/A_i ≤ (A_d − ΣB)/A_d ≤ (A_d − B_1)/(A_d + Σ_{i≥2}B_i)`
(Eq. (S412)). (0-based: `A_1 = A 0`, `A_d = A (d−1)`.) -/
theorem lemma_S5_29 {d : ℕ} (hd : 1 ≤ d) (A B : Fin d → ℝ) (hA0 : 0 < A ⟨0, by omega⟩)
    (hAmono : Monotone A)
    (hB : ∀ i : Fin d, 0 ≤ B i ∧ B i ≤ A i - (if h : 0 < i.val then A ⟨i.val - 1, by omega⟩ else 0)) :
    let A1 := A ⟨0, by omega⟩
    let Ad := A ⟨d - 1, by omega⟩
    let B1 := B ⟨0, by omega⟩
    let SB := ∑ i, B i
    (A1 - SB) / A1 ≤ (A1 - B1) / (A1 + (SB - B1)) ∧
      (A1 - B1) / (A1 + (SB - B1)) ≤ ∏ i, (A i - B i) / A i ∧
      ∏ i, (A i - B i) / A i ≤ (Ad - SB) / Ad ∧
      (Ad - SB) / Ad ≤ (Ad - B1) / (Ad + (SB - B1)) := by sorry

end GeneralQPA

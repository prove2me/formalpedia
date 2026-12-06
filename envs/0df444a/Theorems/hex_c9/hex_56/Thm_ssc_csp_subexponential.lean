-- Prove2me | Theorems.hex_c9.hex_56.Thm_ssc_csp_subexponential
-- name    : ssc_csp_subexponential
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.94601+00:00
-- url     : https://prove2.me/theorems/c9562f6f-8f2d-54e9-b300-70dfd9808f5d
-- title:
--   A one-bit bounded-occurrence CSP decider with the exact quantitative rate
-- statement:
--   For fixed density and encoding-length degrees, the Boolean contraction TM bound implies a deterministic Turing machine deciding bounded-occurrence CSP in $2^{O(n/\sqrt{\log_2 n})}$ transitions and polynomial tape space. Its output is one decision bit. The computation includes the decoder and absorbs the polynomial input overhead.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 2.2, bounded occurrence, p. 4

import Definitions.hex_26.hex_99.Def_SscCsp

theorem ssc_csp_subexponential (A h : ℕ) (tensor : Ssc.TensorSolver A) :
    ∃ (q : ℕ) (M : Ssc.Machine q) (C P : ℕ), 0 < C ∧
      ∀ (n p e : ℕ) (I : Ssc.IncidenceCsp n p e), 16 ≤ n → e+1 ≤ A*n → n+p ≤ A*n →
        (∀ v, (Ssc.leftEdges (Ssc.incidenceNetwork I) v).length ≤ 4) →
        (∀ j, (Ssc.rightEdges (Ssc.incidenceNetwork I) j).length ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊) →
        let input := Ssc.encodeCsp I
        n+input.length+e+6 ≤ (n+2)^h →
        ∃ t : ℕ, Ssc.HaltsUsing M input
          (fun bits => (bits = [true] ∧ Ssc.CspSat I) ∨ (bits = [false] ∧ ¬ Ssc.CspSat I))
          t ((n+2)^P) ∧ (t:ℝ) ≤ (2:ℝ)^((C:ℝ)*Ssc.cspExponent n) := by sorry

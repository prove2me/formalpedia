-- Prove2me | Theorems.hex_d3.hex_48.Thm_ssc_hamiltonicity_time
-- name    : ssc_hamiltonicity_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:39.162157+00:00
-- url     : https://prove2.me/theorems/d348f241-24eb-5a56-af8f-b15239ad1894
-- title:
--   Uniform subexponential time and polynomial space for directed Hamiltonian cycle
-- statement:
--   One fixed finite-state deterministic Turing machine decides whether an $n$-vertex directed graph has a Hamiltonian cycle. It halts using polynomially many tape cells in the input length and, for all sufficiently large $n$, at most $2^{C n (\log_2\log_2 n)^2/\sqrt{\log_2 n}}$ actual transitions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 1.2, p. 2

import Definitions.hex_28.hex_9f.Def_SscInputs

theorem ssc_hamiltonicity_time :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c p n₀ : ℕ), 0 < c ∧ 4 ≤ n₀ ∧
      ∀ (n : ℕ) (edges : Ssc.Arcs n), ∃ t : ℕ,
        Ssc.HaltsUsing M (Ssc.encodeDigraph edges) (Ssc.hamAnswer edges)
          t (((Ssc.encodeDigraph edges).length + 2) ^ p) ∧
          (n₀ ≤ n → (t : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * Ssc.hamExponent n)) := by sorry

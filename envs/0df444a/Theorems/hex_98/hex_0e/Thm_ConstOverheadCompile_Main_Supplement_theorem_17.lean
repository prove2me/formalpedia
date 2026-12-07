-- Prove2me | Theorems.hex_98.hex_0e.Thm_ConstOverheadCompile_Main_Supplement_theorem_17
-- name    : ConstOverheadCompile.Main.Supplement.theorem_17
-- status  : Open
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:45.047535+00:00
-- url     : https://prove2.me/theorems/980e33ba-35e0-5839-87ad-956d4c850422
-- title:
--   Theorem 17 (Holmgren–Rothblum) — bounded-fan-in Boolean multiselection
-- statement:
--   For $n\ge1$ data bits and $m\ge0$ binary indices in $[n]$, a single bounded-fan-in circuit returns all $m$ selected bits. Its size is $O(n+m\log^3 n)$ and its depth is $O(\log(n+m))$, with absolute constants. The Lean domain uses zero-based indices, and allows both repeats and arbitrary ordering. Ceiling logarithms and a $+1$ inside the depth logarithm cover the smallest input sizes. This is the external result cited as [HR24] in the STOC submission.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf Appendix C.1, p. 18, Eq. (75). Justin Holmgren and Ron D. Rothblum, Linear-Size Boolean Circuits for Multiselection, CCC 2024. https://doi.org/10.4230/LIPIcs.CCC.2024.11

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

open AppendixModels in
theorem theorem_17 :
    ∃ C : ℕ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n →
      ∃ c : BoolCircuit (n + m * Nat.clog 2 n) m,
        c.size ≤ C * (n + m * (Nat.clog 2 n) ^ 3) ∧
        circuitDepth c ≤ C * Nat.clog 2 (n + m + 1) ∧
        ∀ (x : Qubits n) (i : Fin m → Fin n) (j : Fin m),
          c.eval (selectInput x i) j = x (i j) := by sorry

end ConstOverheadCompile.Main.Supplement

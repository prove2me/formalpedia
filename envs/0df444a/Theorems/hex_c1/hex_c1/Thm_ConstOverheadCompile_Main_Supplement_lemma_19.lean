-- Prove2me | Theorems.hex_c1.hex_c1.Thm_ConstOverheadCompile_Main_Supplement_lemma_19
-- name    : ConstOverheadCompile.Main.Supplement.lemma_19
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:44.788102+00:00
-- url     : https://prove2.me/theorems/c1c1bb52-303e-57e6-8544-3007384da936
-- title:
--   Lemma 19 — heralded factorial sampler with explicit success factor
-- statement:
--   For each $K\ge1$, a classical Boolean circuit on independent fair input bits returns $k\in\{0,\ldots,K\}$ with probability exactly $\eta_K/(3k!)$ or declares failure. The number of fair bits and the number of elementary gates are each $O(K\log(K+1))$. The rational $\eta_K$ is fixed by Eqs. (93)–(94) and is at least $3/4$. This lower bound is on the timeout factor. The success probability of the whole sampler is $\sum_{k=0}^{K}\eta_K/(3k!)$. The flag can only report an in-range success value.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf Appendix C.2, p. 23, Lemma 19 and Eqs. (93)–(94).

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

open AppendixModels in
theorem lemma_19 :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K →
      (3 / 4 : ℚ) ≤ samplerEta K ∧
      ∃ (r : ℕ) (c : BoolCircuit r (1 + Nat.clog 2 (K + 1))),
        r ≤ C * K * Nat.clog 2 (K + 1) ∧
        c.size ≤ C * K * Nat.clog 2 (K + 1) ∧
        (∀ x : Qubits r, c.eval x 0 = true → sampleValue K (c.eval x) ≤ K) ∧
        ∀ k : Fin (K + 1),
          (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x) = some k)).card : ℚ) /
            (2 : ℚ) ^ r) = samplerEta K / (3 * (k.val.factorial : ℚ)) := by sorry

end ConstOverheadCompile.Main.Supplement

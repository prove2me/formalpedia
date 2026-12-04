-- Prove2me | Theorems.hex_b8.hex_5e.Thm_Erdos1950_theorem_4
-- name    : Erdos1950.theorem_4
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:35:28.462139+00:00
-- url     : https://prove2.me/theorems/b85e0107-bd34-5198-9845-8370201435eb
-- title:
--   Erdős: when p + a_k has positive density
-- statement:
--   Let $a_0<a_1<a_2<\cdots$ be natural numbers with $a_0\ge1$ and $a_k \mid a_{k+1}$ for every $k$. Then the set
--   $$S=\{p+a_k : p \text{ prime},\ k\ge 0\}$$
--   has positive lower density if and only if both of the following hold:
--
--   1. there is $C$ with $\log a_k \le C(k+1)$ for all $k$ (that is, $\limsup_k \frac{\log a_k}{k}<\infty$);
--   2. there is $C$ with $\sum_{d\mid a_i}\frac1d < C$ for all $i$.
--
--   This is Theorem 4 of Erdős (1950). Romanoff's theorem is the case $a_k=2^k$.
--
--   **Formalization Note** The paper indexes the sequence from $1$; here it starts at $0$. Positive lower density is `HasPosLowerDensity`.
-- source:
--   P. Erdos, On integers of the form 2^k + p and some related problems, Summa Brasil. Math. 2, Fasc. 8 (1950), 113-123, https://www.renyi.hu/~p_erdos/1950-07.pdf p. 114, Theorem 4 (conditions (4) and (5)); proof begins p. 120.

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

open Erdos1950

namespace Erdos1950
theorem theorem_4 (a : ℕ → ℕ) (ha0 : 0 < a 0) (hmono : StrictMono a)
    (hdvd : ∀ k, a k ∣ a (k + 1)) :
    HasPosLowerDensity {n : ℕ | ∃ p k : ℕ, p.Prime ∧ n = p + a k} ↔
      ((∃ C : ℝ, ∀ k : ℕ, Real.log (a k) ≤ C * (k + 1)) ∧
        ∃ C : ℝ, ∀ i : ℕ, (∑ d ∈ (a i).divisors, (1 : ℝ) / d) < C) := by sorry
end Erdos1950

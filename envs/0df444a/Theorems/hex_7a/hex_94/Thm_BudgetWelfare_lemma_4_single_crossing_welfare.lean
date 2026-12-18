-- Prove2me | Theorems.hex_7a.hex_94.Thm_BudgetWelfare_lemma_4_single_crossing_welfare
-- name    : BudgetWelfare.lemma_4_single_crossing_welfare
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:05.890368+00:00
-- url     : https://prove2.me/theorems/7a94cf91-ec2e-5420-b37f-1153e60267a5
-- title:
--   Lemma 4 — single-crossing phantom positions at normalization order the welfare
-- statement:
--   **Lemma 4.** Let $n \ge 1$, $P = (p_1,\dots,p_n)$ a profile, and $f_0,\dots,f_n$ and $g_0,\dots,g_n$ the positions of the phantoms of two phantom systems $F_n$, $G_n$ at a time of normalization (respectively) for $P$, i.e. $\sum_j \mathrm{med}(f_0,\dots,f_n,p_{1,j},\dots,p_{n,j}) = \sum_j \mathrm{med}(g_0,\dots,g_n,p_{1,j},\dots,p_{n,j}) = 1$. Let $a^F$ and $a^G$ be the corresponding output allocations. If there is an index $k^\star \in \{-1,0,\dots,n\}$ such that $f_i \ge g_i$ for all $i \in \{0,\dots,k^\star\}$ and $f_i \le g_i$ for all $i \in \{k^\star+1,\dots,n\}$, then $w(a^F) \ge w(a^G)$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: phantom positions f_i, g_i of F_n, G_n at times of normalization; k⋆ ∈ {−1, 0, …, n} → f i t and g i s for phantom systems f, g with normalization times t, s; k⋆ : ℤ with −1 ≤ k⋆ ≤ n; reason: same data; integers encode the index −1
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Lemma 4, pp. 17–18 (PDF pp. 18–19)

import Mathlib
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Lemma 4** (arXiv:2602.23027v2, pp. 17–18, PDF pp. 18–19): let `P ∈ 𝒫_{n,m}`, let `f` and
`g` be phantom systems for `n` voters with times of normalization `t` and `s` for `P`, so that
`f_i = f_i(t)` and `g_i = g_i(s)` are the phantom positions, and let `a^F`, `a^G` be the
corresponding outputs. If there is an index `k⋆ ∈ {−1, 0, …, n}` with `f_i ≥ g_i` for all
`i ∈ {0, …, k⋆}` and `f_i ≤ g_i` for all `i ∈ {k⋆+1, …, n}`, then `w(a^F) ≥ w(a^G)`.

**Formalization Note** `k⋆` is an integer with `−1 ≤ k⋆ ≤ n`. -/
theorem lemma_4_single_crossing_welfare (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (f g : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (hg : IsPhantomSystem n g) (t s : ℝ)
    (ht : IsNormalizationTime f P t) (hs : IsNormalizationTime g P s)
    (kstar : ℤ) (hk₁ : -1 ≤ kstar) (hk₂ : kstar ≤ n)
    (habove : ∀ i : ℕ, i ≤ n → (i : ℤ) ≤ kstar → g i s ≤ f i t)
    (hbelow : ∀ i : ℕ, i ≤ n → kstar < (i : ℤ) → f i t ≤ g i s) :
    welfare P (fun j => phantomMedian g P s j) ≤ welfare P (fun j => phantomMedian f P t j) := by sorry

end BudgetWelfare

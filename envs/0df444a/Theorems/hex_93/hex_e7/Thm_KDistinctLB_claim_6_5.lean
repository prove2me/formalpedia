-- Prove2me | Theorems.hex_93.hex_e7.Thm_KDistinctLB_claim_6_5
-- name    : KDistinctLB.claim_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:59.393488+00:00
-- url     : https://prove2.me/theorems/93e7c795-143e-5932-af5c-fe7f0dc5c2da
-- title:
--   Claim 6.5 — $|M_{\ell+1}|\ge\Omega(n)|M_\ell|$ and $|M_\ell|\ge\Omega(n)|M_{\circ\ell}|$
-- statement:
--   Fix $k\ge2$ and $c_0>0$. There is $c>0$ such that for every $\mu_k$ as in Section 6.1 (one $k$-block, all other blocks smaller, at least $c_0n$ blocks of size $\ell$ for every $\ell\in[k-1]$) and every $\ell\in[k-1]$,
--   $$|M_{\ell+1}|\ge c\,n\,|M_\ell|\qquad\text{and}\qquad |M_\ell|\ge c\,n\,|M_{\circ\ell}| .$$
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: μ_k contains exactly one k-block, all other blocks are smaller, and Ω(n) ℓ-blocks for all ℓ ∈ [k−1] → IsKDistBase k c₀ h: the highlighted block of h is a k-block, every other block has size < k, and there are at least c₀ n blocks of size ℓ for every ℓ ∈ [k−1]; reason: Ω(n) read as an explicit constant c₀ > 0 quantified before n
--   - encoding: M_k: the orbit of μ_k with L⁺_μ the supersets of its only k-block → the orbit of the highlighted partition (μ_k, k-block) with L⁺_μ the supersets of the highlighted block; reason: p. 35: for M_k there is no difference between the highlighted and unhighlighted versions
--   - encoding: μ_ℓ obtained from μ_{ℓ+1} by splitting off one element of its highlighted block → hier: split off the largest element of the highlighted block at each step; reason: the orbit M_ℓ does not depend on which element is split off
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 36, Claim 6.5

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

namespace KDistinctLB

/-- **Claim 6.5** (arXiv:2604.05133v2, p. 36). For `k ≥ 2` and `c₀ > 0` there is `c > 0` such that
for the collections of Section 6.1 (built from `μ_k` with one `k`-block, all other blocks smaller,
and at least `c₀ n` `ℓ`-blocks for every `ℓ ∈ [k−1]`) and every `ℓ ∈ [k−1]`:
`|M_{ℓ+1}| ≥ c n |M_ℓ|` and `|M_ℓ| ≥ c n |M_{∘ℓ}|`. -/
theorem claim_6_5 :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (h : HPart n), IsKDistBase k c₀ h → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
        c * n * (Mcoll h k ℓ).card ≤ (Mcoll h k (ℓ + 1)).card ∧
          c * n * (McollCirc h k ℓ).card ≤ (Mcoll h k ℓ).card := by sorry

end KDistinctLB

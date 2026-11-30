-- Prove2me | Theorems.hex_93.hex_90.Thm_FranklKupavskii2022_EMC_emc_of_trace_empty_bound
-- name    : FranklKupavskii2022.EMC.emc_of_trace_empty_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:03.117909+00:00
-- url     : https://prove2.me/theorems/9390893b-4c01-5da3-ae5a-78ab4b67eadb
-- title:
--   The EMC at the critical $n$ when $|\mathcal F(\emptyset)|$ is small (Lemma 16, condition (27))
-- statement:
--   This is Lemma 16 of the paper under condition (27), written without the auxiliary parameters $q',\lambda,\beta$.
--
--   Put $c=1.666$. For every $\varepsilon>0$ there is $s_0$ such that for all $s\ge s_0$ and $k\ge2$ the following holds. Let $n=\lceil s+(c+\varepsilon)s(k-1)\rceil$, and let $\mathcal F\subseteq\binom{[n]}k$ be an initial (shifted) family with matching number $\nu(\mathcal F)\le s$. Write $\mathcal F(\emptyset)=\{F\in\mathcal F:F\cap[s+1]=\emptyset\}$. If
--   $$|\mathcal F(\emptyset)|\le s\cdot\frac{c-1}{c}\binom{n-s-1}{k-1},$$
--   then
--   $$|\mathcal F|\le\binom nk-\binom{n-s}k .$$
--
--   Since $|\partial\mathcal F(\emptyset)|=\lambda\binom{n-s-1}{k-1}$ and $|\mathcal F(\emptyset)|=q'|\partial\mathcal F(\emptyset)|$, the hypothesis is exactly the paper's condition (27), $\lambda\le\frac{s(c-1)}{q'c}$. The conclusion is the Erdős Matching Conjecture for the family $\mathcal F$ at the critical value of $n$.
--
--   **Formalization Note.** $c=1666/1000$ exactly. $n$ is rounded up (`Nat.ceil`). $\mathcal F(\emptyset)$ is `trace s F ∅`; the natural subtraction in the conclusion is exact.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Lemma 16 and its proof (pp. 10–11), condition (27)

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_69.hex_0d.Def_FranklKupavskii2022_EMC_trace

namespace FranklKupavskii2022.EMC

theorem emc_of_trace_empty_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      n = ⌈(s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1)⌉₊ →
      ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k → IsInitial n k F →
      matchingNumber F ≤ s →
      ((trace s F ∅).card : ℝ) ≤ s * (666 / 1666) * ((n - s - 1).choose (k - 1) : ℝ) →
      F.card ≤ n.choose k - (n - s).choose k := by sorry

end FranklKupavskii2022.EMC

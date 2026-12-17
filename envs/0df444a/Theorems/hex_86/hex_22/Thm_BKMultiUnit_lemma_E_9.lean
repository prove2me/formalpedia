-- Prove2me | Theorems.hex_86.hex_22.Thm_BKMultiUnit_lemma_E_9
-- name    : BKMultiUnit.lemma_E_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:59.761873+00:00
-- url     : https://prove2.me/theorems/8622f795-4ab1-557d-a54f-405addbb051a
-- title:
--   Lemma E.9 — single crossing of (n+k)·η_{s:n+k−1} and Γ·n·η_{m:n−1} for the Supply-Limiting VCG (corrected: second clause at q = 1 outside two parameter families)
-- statement:
--   **Lemma E.9 (Single-crossing property).** For all $m,n,k,s\in\mathbb N$ with $1\le s\le m\le n$ and every $\Gamma\in(0,1]$ there is a threshold $q^\dagger\in[0,1]$ with
--   $$(n+k)\,\eta_{s:n+k-1}(q)\ \ge\ \Gamma\, n\,\eta_{m:n-1}(q)\quad\text{for all }q\in[0,q^\dagger],$$
--   $$(n+k)\,\eta_{s:n+k-1}(q)\ \le\ \Gamma\, n\,\eta_{m:n-1}(q)\quad\text{for all }q\in[q^\dagger,1],$$
--   except at the endpoint $q=1$ when $k=0,\ n=s+1$ and ($m=n$ or $\Gamma<1$), or when $k=1,\ n=s$ (where it fails as printed).
--   Here $\eta_{m:N}(q)=N\binom{N-1}{m-1}(1-q)^{N-m}q^{m-1}$, which is $0$ when $m>N$.
--
--   Differences from the source:
--   - correction: second inequality for all q ∈ [q†, 1] → second inequality for all q ∈ [q†, 1] except q = 1 when (k = 0, n = s + 1, m = n or Γ < 1) or (k = 1, n = s); reason: false as printed at q = 1, which lies in [q†, 1] for every q†: n = 2, m = s = 1, k = 0, Γ = 1/2 gives 2·η_{1:1}(1) = 2 > 1 = Γ·2·η_{1:1}(1). At q = 1 the left side (n+k)η_{s:n+k−1}(1) is nonzero only if n+k−1 = s and the right side only if n−1 = m, so with s ≤ m ≤ n the endpoint fails exactly when k = 0, n = s+1 and (m = n or Γ < 1), or k = 1, n = s. The proof's sign analysis is on (0,1); a single point does not affect the integrals of Proposition 5.1. Excluded cases: the point q = 1 in those families only
--   - reading: "Given any m, n, k ∈ ℕ (m ≤ n)", with s and Γ free → 1 ≤ s ≤ m ≤ n, k ∈ ℕ, and ∀ Γ ∈ (0, 1]; reason: s ∈ [m] is the supply and Γ ∈ (0,1] the target ratio of Proposition 5.1, where the lemma is applied
--   - reading: η_{m:n−1} at m = n → the density formula, which is 0 at m = n; reason: the lemma compares densities pointwise; the proof's displayed formula (n−1)·C(n−2, m−1)·… gives 0
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.9, p. 48

import Mathlib
import Definitions.hex_26.hex_d3.Def_BKMultiUnit_orderStatDensity

namespace BKMultiUnit

/-- **Lemma E.9** (Single-crossing property; Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.9,
p. 48 (PDF p. 48)). Given any `m, n, k ∈ ℕ` (`m ≤ n`) [a supply `s ∈ [m]` and `Γ ∈ (0, 1]`], there
exists a threshold quantile `q† ∈ [0, 1]` such that `(n + k) · η_{s:n+k−1}(q) ≥ Γ · n · η_{m:n−1}(q)`
for all `q ∈ [0, q†]` and `(n + k) · η_{s:n+k−1}(q) ≤ Γ · n · η_{m:n−1}(q)` for all `q ∈ [q†, 1]`.

Formalization Note. `s ∈ [m] = {1, …, m}` and `Γ ∈ (0, 1]` come from the proof of Proposition 5.1
and are quantified; `η` is the density formula `orderStatDensity` (binomial convention:
`η_{n:n−1} = 0` when `m = n`). The second inequality is stated on `[q†, 1]`
except at the endpoint `q = 1` in the parameter families where it fails there as printed (`q = 1` lies
in `[q†, 1]` for every `q†`): `k = 0, n = s + 1` with `m = n` or `Γ < 1` (e.g. `n = 2, m = s = 1,
Γ = 1/2`: `2 · η_{1:1}(1) = 2 > 1 = Γ · 2 · η_{1:1}(1)`), and `k = 1, n = s` (then `m = n`:
`(n + 1) η_{n:n}(1) = (n + 1) n > 0`). These are exactly the cases in which
`(n + k) η_{s:n+k−1}(1) > Γ n η_{m:n−1}(1)`; every other instance of the printed claim is kept.
A single point does not affect any integral. -/
theorem lemma_E_9 (m n k s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) (hmn : m ≤ n) (Γ : ℝ)
    (hΓ : Γ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ qd ∈ Set.Icc (0 : ℝ) 1,
      (∀ q ∈ Set.Icc 0 qd,
        Γ * n * orderStatDensity m (n - 1) q ≤ ((n + k : ℕ) : ℝ) * orderStatDensity s (n + k - 1) q) ∧
      (∀ q ∈ Set.Icc qd 1,
        (q = 1 → ¬ (k = 0 ∧ n = s + 1 ∧ (m = n ∨ Γ < 1)) ∧ ¬ (k = 1 ∧ n = s)) →
        ((n + k : ℕ) : ℝ) * orderStatDensity s (n + k - 1) q ≤ Γ * n * orderStatDensity m (n - 1) q) := by sorry

end BKMultiUnit

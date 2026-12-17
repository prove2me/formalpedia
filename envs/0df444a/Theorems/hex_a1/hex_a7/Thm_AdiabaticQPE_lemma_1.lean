-- Prove2me | Theorems.hex_a1.hex_a7.Thm_AdiabaticQPE_lemma_1
-- name    : AdiabaticQPE.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:51.43232+00:00
-- url     : https://prove2.me/theorems/a1a73e18-e6e2-54b3-b810-6af5d9644e53
-- title:
--   Lemma 1 — product stability of the weights $M_n$
-- statement:
--   Fix $q>1$ and let $M_n=n!\,[\log(n+e)]^{qn}$. There is a constant $C_M\ge1$, depending only on $q$, such that:
--
--   1. for all nonnegative integers $a,b,r$ and $0\le\ell\le r$,
--   $$
--   \binom r\ell M_{a+\ell}M_{b+r-\ell}\le C_M^{\,a+b+r+1}M_{a+b+r}\qquad(22);
--   $$
--   2. for all $p$ and nonnegative integers $a_1,\dots,a_p$, $r_1,\dots,r_p$ with $a=\sum_ja_j$, $r=\sum_jr_j$,
--   $$
--   \binom{r}{r_1,\dots,r_p}\prod_{j=1}^pM_{a_j+r_j}\le C_M^{\,a+r+p}M_{a+r}\qquad(23);
--   $$
--   3. for all $N\ge1$,
--   $$
--   M_{N+1}\le C_M^{\,N}\big(N[\log(N+e)]^q\big)^N\qquad(24).
--   $$
--
--   These product bounds are what make the Denjoy–Carleman class closed under products and derivatives, and they control every Leibniz expansion in the superadiabatic estimate.
--
--   **Formalization Note** One constant serves all three bounds (the paper increases $C_M$ once for (24)).
--
--   Differences from the source:
--   - reading: a constant $C_M$ for (22)–(23), and (24) 'after increasing $C_M$' → one constant $C_M\ge1$ for all three bounds; reason: a constant valid after the increase also satisfies (22)–(23), since $C_M\ge1$ and the exponents are nonnegative
--   - encoding: $a_j, r_j$ for $j=1,\dots,p$ and the multinomial coefficient → families indexed by `Fin p` and `Nat.multinomial`, $p=0$ allowed; reason: for $p=0$ both sides equal $1$; no instance changes
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Lemma 1, p. 7–8

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

namespace AdiabaticQPE

/-- **Lemma 1 (Product stability)**, arXiv:2605.22770v1, p. 7–8, Eqs. (22)–(24).
For `q > 1` there is one constant `C_M ≥ 1` such that, with `M_n = n! [log(n + e)]^{q n}`:
(22) `C(r, ℓ) M_{a+ℓ} M_{b+r−ℓ} ≤ C_M^{a+b+r+1} M_{a+b+r}` for all `a, b, r` and `0 ≤ ℓ ≤ r`;
(23) `(r choose r₁,…,r_p) ∏ⱼ M_{aⱼ+rⱼ} ≤ C_M^{a+r+p} M_{a+r}` with `a = ∑ aⱼ`, `r = ∑ rⱼ`;
(24) `M_{N+1} ≤ C_M^N (N [log(N + e)]^q)^N` for `N ≥ 1`. -/
theorem lemma_1 (q : ℝ) (hq : 1 < q) :
    ∃ CM : ℝ, 1 ≤ CM ∧
      (∀ a b r l : ℕ, l ≤ r →
        (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l) ≤ CM ^ (a + b + r + 1) * Mw q (a + b + r)) ∧
      (∀ (p : ℕ) (as rs : Fin p → ℕ),
        (Nat.multinomial Finset.univ rs : ℝ) * ∏ j, Mw q (as j + rs j) ≤
          CM ^ (∑ j, as j + ∑ j, rs j + p) * Mw q (∑ j, as j + ∑ j, rs j)) ∧
      (∀ N : ℕ, 1 ≤ N →
        Mw q (N + 1) ≤ CM ^ N * ((N : ℝ) * Real.log ((N : ℝ) + Real.exp 1) ^ q) ^ N) := by sorry

end AdiabaticQPE

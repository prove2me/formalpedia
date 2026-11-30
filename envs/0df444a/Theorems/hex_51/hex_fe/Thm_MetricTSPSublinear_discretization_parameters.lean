-- Prove2me | Theorems.hex_51.hex_fe.Thm_MetricTSPSublinear_discretization_parameters
-- name    : MetricTSPSublinear.discretization_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:02.693326+00:00
-- url     : https://prove2.me/theorems/51fe661d-6aad-5b9f-8430-1679991508e5
-- title:
--   Sections 7–9: $\sigma=\varepsilon\widehat M/100n$, $9n\sigma\le\varepsilon\widehat M$, $i_{\max}=O(n^{a/10})$, $U^*=200n/\varepsilon$
-- statement:
--   The discretization parameters of Azarmehr–Behnezhad and the identities the analysis uses for them.
--
--   - Section 7.1.2: "$\sigma=\varepsilon\widehat M/100n$ is the discretization scale".
--   - Lemma 8.1: "use $9n\sigma\le\varepsilon\widehat M$".
--   - Section 9.2.2: "$i_{\max}=\lambda r/\sigma=O(n^{a/10})$", and "Let $U^*=2\widehat M/\sigma$ be an upper bound for the total number of segments. We discard any segment $e$ with $D(e)>\frac{\Delta|U|}{\varepsilon U^*}=O(n^{1/3+a/10})$". Here $|U|=n\,i_{\max}$ is the number of potential representations and $\Delta=n^{1/3}$.
--
--   **Setting.** Let $\widehat M>0$, $\varepsilon>0$, $n>0$, and let $\lambda,a$ be real. Put $\sigma=\varepsilon\widehat M/(100n)$ and $r=\widehat M n^{-1+a/10}$.
--
--   **Claim.**
--
--   1. $9n\sigma\le\varepsilon\widehat M$.
--   2. $U^*=\dfrac{2\widehat M}{\sigma}=\dfrac{200n}{\varepsilon}$.
--   3. $i_{\max}=\dfrac{\lambda r}{\sigma}=\dfrac{100\lambda}{\varepsilon}\,n^{a/10}$.
--   4. With $|U|=n\,i_{\max}$ and $\Delta=n^{1/3}$,
--   $$\frac{\Delta\,|U|}{\varepsilon U^*}=\frac{\lambda}{2\varepsilon}\,n^{1/3+a/10}.$$
--
--   For constant $\lambda$ and $\varepsilon$, these give $i_{\max}=O(n^{a/10})$ and the discard threshold $O(n^{1/3+a/10})$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 7.1.2 (p.23), end of Section 8 (p.33), Section 9.2.2 (pp.38-39)

import Mathlib

namespace MetricTSPSublinear

theorem discretization_parameters (Mhat ε lam a n : ℝ) (hM : 0 < Mhat) (hε : 0 < ε) (hn : 0 < n) :
    9 * n * (ε * Mhat / (100 * n)) ≤ ε * Mhat ∧
    2 * Mhat / (ε * Mhat / (100 * n)) = 200 * n / ε ∧
    lam * (Mhat * n ^ (-1 + a / 10)) / (ε * Mhat / (100 * n)) = 100 * lam / ε * n ^ (a / 10) ∧
    n ^ (1 / 3 : ℝ) * (n * (100 * lam / ε * n ^ (a / 10))) / (ε * (200 * n / ε)) =
      lam / (2 * ε) * n ^ (1 / 3 + a / 10) := by sorry

end MetricTSPSublinear

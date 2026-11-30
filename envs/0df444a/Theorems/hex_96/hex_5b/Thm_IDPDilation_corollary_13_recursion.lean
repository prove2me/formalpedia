-- Prove2me | Theorems.hex_96.hex_5b.Thm_IDPDilation_corollary_13_recursion
-- name    : IDPDilation.corollary_13_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:32.596266+00:00
-- url     : https://prove2.me/theorems/965b3768-b73f-575c-99a8-62d8877c86e1
-- title:
--   Corollary 13: solving $f(d+1)\le2^{cK^{2^d}}f(d)$ gives $f(d)\le2^{cK^{2^d}}$
-- statement:
--   Let $c\ge0$ and $K\ge2$ be integers and let $f:\mathbb Z_{\ge0}\to\mathbb Z_{\ge0}$ satisfy
--
--   $$f(0)=1,\qquad f(d+1)\le2^{\,c\,K^{2^d}}\,f(d)\quad(d\ge0).$$
--
--   Then for every $d\ge0$,
--
--   $$f(d)\le2^{\,c\,K^{2^d}} .$$
--
--   In the proof of Corollary 13 of Ligthart, $f(d)$ is the dilation that establishes the IDP for matrices with coefficients in $\{-\Delta,\dots,\Delta\}$ and dual treedepth at most $d$. The induction step gives $f(d+1)=2^{O(U)}f(d)$ with Graver complexity $U=O(\Delta)^{2^d}$, i.e. $K=O(\Delta)$. This lemma is the final step 'Solving the recursion for $f$ yields Corollary 13', giving $M=2^{O(\Delta)^{2^d}}$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Corollary 13, p. 13: 'Therefore, A has the IDP after an M-dilation where M = 2^{O(U)}·f(d) = 2^{O(∆)^{2^d}}·f(d). Set f(d+1) = M. Solving the recursion for f yields Corollary 13.' (with f(0) = 1).

import Mathlib

namespace IDPDilation

theorem corollary_13_recursion (c K : ℕ) (hK : 2 ≤ K) (f : ℕ → ℕ) (h0 : f 0 = 1)
    (hstep : ∀ d, f (d + 1) ≤ 2 ^ (c * K ^ 2 ^ d) * f d) :
    ∀ d, f d ≤ 2 ^ (c * K ^ 2 ^ d) := by
  sorry

end IDPDilation

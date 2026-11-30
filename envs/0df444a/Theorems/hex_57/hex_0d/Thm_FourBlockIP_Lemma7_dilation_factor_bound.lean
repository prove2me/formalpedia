-- Prove2me | Theorems.hex_57.hex_0d.Thm_FourBlockIP_Lemma7_dilation_factor_bound
-- name    : FourBlockIP.Lemma7.dilation_factor_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:32:21.932719+00:00
-- url     : https://prove2.me/theorems/570d834a-005d-5b04-b96f-020e5634812e
-- title:
--   The enlarged period $2pM$ costs only $2^{O(p\log p)}$ (Koutecký–Lassota–Ligthart, proof of Lemma 7)
-- statement:
--   For all integers $p,M\ge0$, writing $\bar p=\max(p,1)$,
--
--   $$(2\bar pM)^p\ \le\ M^p\cdot2^{\,p\,(\lfloor\log_2\bar p\rfloor+2)} .$$
--
--   In the proof of Lemma 7, Lemma 1 upgrades integer midpoint convexity of the value function with period $M$ to convex extensibility with the larger period $M'=2pM$, and Lemma 6 is applied with $M'$. The inequality shows that the factor $(M')^p$ in the running time of Lemma 6 exceeds $M^p$ only by $2^{O(p\log p)}$, which is absorbed into the factor $2^{O(p^2\log p)}$. Hence the running time of Lemma 7 keeps the form $M^p\cdot2^{O(p^2\log p)}$.
--
--   **Formalization Note** $\bar p=\max(p,1)$ makes the statement meaningful for $p=0$, and $\lfloor\log_2\bar p\rfloor$ is `Nat.log 2`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 8, proof of Lemma 7: 'Hence, we may apply Lemma 6 for M′ = 2pM to solve (7). Note that the running time factor that depends on p remains (2pM)^p · 2^{O(p² log p)} = M^p · 2^{O(p log p)} · 2^{O(p² log p)} = M^p · 2^{O(p² log p)}.'

import Mathlib

namespace FourBlockIP.Lemma7

theorem dilation_factor_bound (p M : ℕ) :
    (2 * max p 1 * M) ^ p ≤ M ^ p * 2 ^ (p * (Nat.log 2 (max p 1) + 2)) := by sorry

end FourBlockIP.Lemma7

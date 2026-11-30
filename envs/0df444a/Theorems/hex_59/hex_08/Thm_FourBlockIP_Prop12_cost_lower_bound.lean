-- Prove2me | Theorems.hex_59.hex_08.Thm_FourBlockIP_Prop12_cost_lower_bound
-- name    : FourBlockIP.Prop12.cost_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:22:31.288481+00:00
-- url     : https://prove2.me/theorems/5908df24-a264-5c43-ae79-2af58043b81e
-- title:
--   Proposition 12 of KLL: infeasible-block candidates cost at least $\min\{|k-t|,|t|\}$
-- statement:
--   Let $k\ge0$, let $0\le w\le k$ (in the application $w=\mathbf 1^\top x$ for a binary $x\in\{0,1\}^k$), let $d\ge1$ be an integer (the defect $\|Qx-u\|_1$), and let $t\in\mathbb Z$. Then
--
--   $$k\,d+|w-t|\ \ge\ \min\{|k-t|,\ |t|\}.$$
--
--   In the proof of Proposition 12 of Koutecký–Lassota–Ligthart, the value function is $h(t)=\min\{k\|Qx-u\|_1+|\mathbf 1^\top x-t|\}$ over binary $(x,u)$. The pairs $(\mathbf 0,\mathbf 0)$ and $(\mathbf 1,\mathbf 1)$ give the values $|t|$ and $|k-t|$, and every other pair has defect $d\ge1$. This inequality shows those other pairs never beat the two special ones, which yields the closed form $h(t)=\min\{|2T+1-t|,|t|\}$.
--
--   **Formalization Note** All quantities are integers; $k,w,d$ are natural numbers.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 19, proof of Proposition 12: 'h(t) = min{k·∥Qx − u∥_1 + |1^T x − t| | x ∈ {0,1}^k, u ∈ {0,1}^k}. ... Consider any other solution (x, u) ∉ {(0,0), (1,1)}. Following the previous argument, Qx − u cannot be zero, which implies that ∥Qx − u∥_1 ≥ 1. This shows that such solution has an objective value of at least k + |1^T x − t|, which is at least as large as |k − t| or |t|.'

import Mathlib

namespace FourBlockIP.Prop12

theorem cost_lower_bound (k w d : ℕ) (hw : w ≤ k) (hd : 1 ≤ d) (t : ℤ) :
    min |(k : ℤ) - t| |t| ≤ (k : ℤ) * d + |(w : ℤ) - t| := by sorry

end FourBlockIP.Prop12

-- Prove2me | Theorems.hex_7a.hex_f6.Thm_RecoveryStorage3SUM_Tradeoff_collision_label_bound
-- name    : RecoveryStorage3SUM.Tradeoff.collision_label_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:23:22.912195+00:00
-- url     : https://prove2.me/theorems/7af6dc06-7e30-543a-9709-09fbec144d18
-- title:
--   Claim 4.2, generalized: $q(f)\le k/N+\sum_{r<p}|f^{-1}(r)|^2/N^2$
-- statement:
--   A collision-probability bound for self-maps with small label fibres. This generalizes Claim 4.2 (p.10).
--
--   Let $N\ge1$ and let $f:[N]\to[N]$ be a self-map of $[N]=\{0,\dots,N-1\}$. Let $c_r=|f^{-1}(r)|$, and let $q(f)=\Pr_{x,x'}[f(x)=f(x')]=\sum_r (c_r/N)^2$ be the collision probability of $f$ for independent uniform $x,x'\in[N]$. Fix a split point $p$, and call the points $r\ge p$ labels. If every label has at most $k$ preimages, i.e. $c_r\le k$ for all $r\ge p$, then
--
--   $$q(f)\le\frac kN+\frac1{N^2}\sum_{r<p}c_r^2 .$$
--
--   Claim 4.2 is the special case $N=2p$, $k=2$. There, the padded map $G^{(k)}_i$ sends marked pairs and dummies to labels $p+(x\bmod p)$, each label has at most two preimages, and the bound reads $q(G^{(k)}_i)\le 1/p+\sum_{r\in[p]}d_{i,r}^2/(4p^2)$. The general form shows that the label region costs only $k/N$, however the residues and labels are arranged. This is the term that enters the Fiat–Naor space bound $\tilde O(\sqrt{N^3q/T})$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Claim 4.2 and its proof ('for r not in [p], f^{-1}(r) has at most two preimages'), p.10; generalized to self-maps of [N] with at most k preimages per label

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of Claim 4.2, p.10, to any self-map `f : [N] → [N]` and any split point `p`:
if every label `r ≥ p` has at most `k` preimages, then the collision probability satisfies
`q(f) = ∑_r (|f⁻¹(r)| / N)² ≤ k / N + ∑_{r < p} |f⁻¹(r)|² / N²`. Claim 4.2 is the case
`N = 2p`, `k = 2`, where `k / N = 1/p`. -/
theorem collision_label_bound (N p k : ℕ) (hN : 0 < N) (f : Fin N → Fin N)
    (hk : ∀ r : Fin N, p ≤ r.val → (Finset.univ.filter (fun x => f x = r)).card ≤ k) :
    (∑ r : Fin N, ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
      (k : ℝ) / N + (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < p),
        ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (N : ℝ) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff

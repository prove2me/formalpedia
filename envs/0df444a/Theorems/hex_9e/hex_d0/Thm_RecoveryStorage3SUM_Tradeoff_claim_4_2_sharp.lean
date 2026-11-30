-- Prove2me | Theorems.hex_9e.hex_d0.Thm_RecoveryStorage3SUM_Tradeoff_claim_4_2_sharp
-- name    : RecoveryStorage3SUM.Tradeoff.claim_4_2_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:54.951229+00:00
-- url     : https://prove2.me/theorems/9ed0959d-0c62-5743-835b-00f9a9d6a729
-- title:
--   Claim 4.2 is tight: $q(f)=1/p+\sum_{r<p}d_r^2/4p^2$ for $f(x)=p+(x\bmod p)$
-- statement:
--   Claim 4.2 (p.10) is tight.
--
--   Let $p\ge1$. Claim 4.2 concerns self-maps $f:[2p]\to[2p]$ that send every diverted point $x$, i.e. every $x$ with $f(x)\ge p$, to the label $p+(x\bmod p)$. For every such map it states
--
--   $$q(f)=\sum_{r\in[2p]}\Bigl(\frac{|f^{-1}(r)|}{2p}\Bigr)^2\ \le\ \frac1p+\frac{1}{4p^2}\sum_{r<p}|f^{-1}(r)|^2 ,$$
--
--   where $q(f)$ is the collision probability for independent uniform $x,x'\in[2p]$.
--
--   This bound is attained. There exists such a map, namely $f(x)=p+(x\bmod p)$, for which equality holds. This is the padded map $G^{(k)}_i$ in the extreme case where every pair is marked. Every residue then has an empty preimage, every label has exactly the two preimages $r-p$ and $r$, and both sides equal $1/p$. So the additive term $1/p$ that the labels contribute cannot be reduced in general. Any improvement of Claim 4.2 must use more information about $f$ than the label rule.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Claim 4.2 ('q(G) <= 1/p + sum_{r in [p]} d_{i,r}^2/4p^2') and the definition of G (marked pairs and dummies sent to p + (x mod p)), p.10; sharpness

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sharpness of Claim 4.2, p.10: the bound `q(G) ≤ 1/p + ∑_{r<p} d_r² / (4p²)` for padded
self-maps of `[2p]` that send every diverted point `x` to the label `p + (x mod p)` cannot be
improved, not even by dropping part of the `1/p` term: the map `x ↦ p + (x mod p)` (every point
diverted, as when all pairs are marked) attains it with equality. -/
theorem claim_4_2_sharp (p : ℕ) (hp : 0 < p) :
    ∃ f : Fin (2 * p) → Fin (2 * p), (∀ x, p ≤ (f x).val → (f x).val = p + x.val % p) ∧
      (∑ r : Fin (2 * p), ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (2 * p) ^ 2 =
        1 / p + (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p),
          ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (4 * p ^ 2) := by sorry

end RecoveryStorage3SUM.Tradeoff

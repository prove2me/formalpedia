-- Prove2me | Theorems.hex_6d.hex_11.Thm_RecoveryStorage3SUM_Tradeoff_claim_4_2
-- name    : RecoveryStorage3SUM.Tradeoff.claim_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:35:59.880046+00:00
-- url     : https://prove2.me/theorems/6d11da71-33e1-5f28-8530-052009d038ad
-- title:
--   Claim 4.2: collision probability of the padded map $G_i^{(k)}$
-- statement:
--   Claim 4.2 (collision probability of the padded map), p.10.
--
--   Let $p\ge1$ and let $G:[2p]\to[2p]$ be a self-map such that every point sent into the label range $[p,2p)$ is sent to the label $p+(x\bmod p)$:
--
--   $$G(x)\ge p\ \Longrightarrow\ G(x)=p+(x\bmod p).$$
--
--   For $r\in[2p]$ let $d_r=|G^{-1}(r)|$, and let $q(G)=\sum_{r\in[2p]}\Pr[G(x)=r]^2=\sum_r d_r^2/(2p)^2$ be the collision probability of $G$ for $x$ uniform on $[2p]$. Then
--
--   $$q(G)\le\frac1p+\frac{\sum_{r\in[p]}d_r^2}{4p^2}.$$
--
--   In the paper $G=G^{(k)}_i$ is the padded map: unmarked pairs go to their residue $(a_x+b_x)\bmod p$, and marked pairs and dummies are diverted to $p+(x\bmod p)$. Thus $d_r=d_{i,r}$ for residues $r<p$, and the claim bounds the collision probability of every map fed to the Fiat–Naor inversion structure (Lemma 2.3) by the residue loads.
--
--   **Formalization Note** $[2p]$ is `Fin (2 * p)`; $d_r$ is the cardinality of the fibre of $G$ over $r$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Claim 4.2 and Figure 4, p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Claim 4.2, p.10: the padded self-map `G : [2p] → [2p]` sends every diverted point `x` to the
label `p + (x mod p)`. Its collision probability `q(G) = ∑_r Pr[G(x)=r]²` (x uniform on `[2p]`)
is at most `1/p + ∑_{r<p} d_r² / (4p²)`, where `d_r` is the size of the preimage of the residue `r`. -/
theorem claim_4_2 (p : ℕ) (hp : 0 < p) (f : Fin (2 * p) → Fin (2 * p))
    (hf : ∀ x, p ≤ (f x).val → (f x).val = p + x.val % p) :
    (∑ r : Fin (2 * p), ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (2 * p) ^ 2 ≤
      1 / p + (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p),
        ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (4 * p ^ 2) := by sorry

end RecoveryStorage3SUM.Tradeoff

-- Prove2me | Theorems.hex_c8.hex_72.Thm_UntelegraphableEnc_corollary_21
-- name    : UntelegraphableEnc.corollary_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:06:24.75064+00:00
-- url     : https://prove2.me/theorems/c8720f85-b774-5650-a2d6-16409a9e51ed
-- title:
--   Corollary 21 — approximate t-to-(t+1) minimality: if c^N_{t→t+1}(Q_{r,n}) = 1/N + δ then c^N_{t→t+1}(Q) ≥ 1/N + δ/(56Nt² + 1)
-- statement:
--   **Corollary 21.** Let $\mathcal Q=(M,K,\pi,H,\{\sigma^k_m\})$ be a correct QECM and write $r=\dim H-|M|+1$ and $n=|M|$. Then, if $c^N_{t\to t+1}(\mathcal Q_{r,n})=\frac1N+\delta$, then
--   $$c^N_{t\to t+1}(\mathcal Q)\ge\frac1N+\frac\delta{56Nt^2+1}.$$
--   Values are over all channels; $1\le N\le|M|$, every $t\in\mathbb N$, $\delta\in\mathbb R$.
--
--   Differences from the source:
--   - encoding: $r=\dim H-|M|+1$ → the natural number $\dim H+1-|M|$; reason: correctness forces $|M|\le\dim H$, so no truncation occurs
--   - encoding: $N\in\mathbb N$ → $1\le N\le|M|$; reason: an $N$-message attack needs $N$ messages of $M$ and $1/N$ needs $N\ge1$; for other $N$ the value is undefined
--   - reading: correctness: $\int_K\operatorname{Tr}(P^k_m\sigma^k_m)\,d\pi(k)\ge1-\varepsilon$ → the same, with the integrand required to be integrable; reason: so that the integral is the Lebesgue integral the paper writes; a non-integrable integrand gives no meaningful bound
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Corollary 21, p. 35

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Corollary 21** (arXiv:2510.00903v1, Corollary 21, p. 35). Let `Q = (M, K, π, H, {σ^k_m})` be a
correct QECM and write `r = dim H − |M| + 1` and `n = |M|`. Then, if `c^N_{t→t+1}(Q_{r,n}) = 1/N + δ`,
then `c^N_{t→t+1}(Q) ≥ 1/N + δ/(56Nt² + 1)`.

Values over all channels; `1 ≤ N ≤ |M|`, every `t ∈ ℕ`, `δ` real. -/
theorem corollary_21 (Q : QECM) (hQ : IsQECM Q) (hcorr : IsCorrect Q) (N t : ℕ) (hN1 : 1 ≤ N)
    (hN : N ≤ Fintype.card Q.M) (δ : ℝ)
    (hδ : cloningValue (haarQECM (Fintype.card Q.ι + 1 - Fintype.card Q.M) (Fintype.card Q.M))
      N t (t + 1) allChannels = 1 / N + δ) :
    1 / (N : ℝ) + δ / (56 * N * (t : ℝ) ^ 2 + 1) ≤ cloningValue Q N t (t + 1) allChannels := by sorry

end UntelegraphableEnc

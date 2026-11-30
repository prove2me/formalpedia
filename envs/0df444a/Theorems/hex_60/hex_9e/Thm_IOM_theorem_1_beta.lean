-- Prove2me | Theorems.hex_60.hex_9e.Thm_IOM_theorem_1_beta
-- name    : IOM.theorem_1_beta
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:57:15.154387+00:00
-- url     : https://prove2.me/theorems/609eaf6f-d777-40af-8090-97c0f9a2f0d2
-- title:
--   §7.5 — the privacy bound with β(r_max) in place of 2^22
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary that on every path makes at most $q$ queries, with total plaintext length at most $\sigma$ blocks, every nonce at most $\ell_N$ blocks long and every plaintext at most $\ell_M$ blocks long, never repeats a nonce, and keeps every query in GCM's domain. If $\ell_M \le r_{\max}$, then
--   $$\Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_P} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1] \le \frac{0.5(\sigma + q + 1)^2}{2^{128}} + \frac{\beta(r_{\max})\, q (\sigma + q)(\ell_N + 1)}{2^{128}},$$
--   with $P$ a uniformly random permutation of 128-bit blocks, $\text{\textdollar}$ the random-bits oracle, and $\beta(r_{\max}) = \max\{\alpha_r \mid 0 \le r \le r_{\max}\}$.
--
--   **Formalization note.** This is Theorem 1 with the constant replaced as the paragraph says, for privacy only (the authenticity half belongs with Theorem 2). $\beta(r_{\max})$ is the maximum of $\alpha_r$ on $[0, r_{\max}]$, as in the Corollary 2 milestone.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 13, §7.5, Use of Corollary 2 (privacy)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem theorem_1_beta (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN ℓM rmax : ℕ) (A : PrivAdv)
    (hA : PrivResourcesMax τ q σ ℓN ℓM A) (hM : ℓM ≤ rmax) :
    advPriv τ randPerm A ≤
      0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 + beta rmax * q * (σ + q) * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM

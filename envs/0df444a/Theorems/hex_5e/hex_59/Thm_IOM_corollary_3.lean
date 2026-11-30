-- Prove2me | Theorems.hex_5e.hex_59.Thm_IOM_corollary_3
-- name    : IOM.corollary_3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:56:54.482773+00:00
-- url     : https://prove2.me/theorems/5e59d022-e17e-40f3-a139-14e4d676b2da
-- title:
--   Corollary 3 — the privacy bound with 96-bit nonces
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary that on every path makes at most $q$ queries, with total plaintext length at most $\sigma$ blocks and every nonce at most $\ell_N$ blocks long, never repeats a nonce, keeps every query in GCM's domain, and uses only nonces of exactly 96 bits. Then
--   $$\Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_P} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1] \le \frac{0.5(\sigma + q + 1)^2}{2^{128}},$$
--   with $P$ a uniformly random permutation of 128-bit blocks and $\text{\textdollar}$ the random-bits oracle.
--
--   **Formalization note.** "Then" carries over Theorem 1's hypotheses on $\mathcal{A}$ ($q$, $\sigma$, $\ell_N$), as the corollary's bound uses $q$ and $\sigma$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 11, Corollary 3

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem corollary_3 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) (h96 : PrivNonces96 τ A) :
    advPriv τ randPerm A ≤ 0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 := by sorry

end IOM

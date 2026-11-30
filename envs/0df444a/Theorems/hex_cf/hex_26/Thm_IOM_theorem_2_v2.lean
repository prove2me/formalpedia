-- Prove2me | Theorems.hex_cf.hex_26.Thm_IOM_theorem_2_v2
-- name    : IOM.theorem_2_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T23:03:34.65296+00:00
-- url     : https://prove2.me/theorems/cf26253c-36df-534c-8408-81eb166797e1
-- title:
--   Theorem 2 — GCM's authenticity bound, with Case (C)'s term
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be an authenticity adversary, an interaction tree, every path of which is finite, that makes encryption queries $(N, A, M)$ and decryption queries $(N, A, C, T)$, draws random numbers and outputs a bit. Suppose that on every run of $\mathcal{A}$ with GCM's encryption and decryption oracles under any permutation of the blocks (for every value of $\mathcal{A}$'s random draws), $\mathcal{A}$ makes at most $q$ encryption and at most $q'$ decryption queries; the total plaintext length of the encryption queries is at most $\sigma$ blocks; every nonce, of either kind of query, is at most $\ell_N$ blocks long; every input length $|A|_{128} + |M|_{128}$, respectively $|A|_{128} + |C|_{128}$, is at most $\ell_A$ blocks; encryption nonces are never repeated and encryption queries are in GCM's domain; decryption tags are $\tau$ bits long; no decryption query is repeated; and no decryption query is $(N, A, C, T)$ after the encryption oracle returned $(C, T)$ for a query $(N, A, M)$. Let $P$ be a uniformly random permutation of 128-bit blocks, answering encryption queries with GCM's encryption under $P$ and decryption queries with GCM's decryption, which returns $\bot$ when the tag does not verify or the input is outside GCM's domain. Then the probability that $\mathcal{A}$ forges, i.e. some decryption query $(N, A, C, T)$ returns a bit string and $(C, T)$ was not returned by the encryption oracle for a query $(N, A, M)$, is at most
--   $$\frac{0.5(\sigma + q + q' + 1)^2}{2^{128}} + \frac{2^{22}(q + q' + 1)(\sigma + q)(\ell_N + 1)}{2^{128}} + \frac{q'(\ell_N + 1)}{2^{128}} + \frac{q'(\ell_A + 1)}{2^\tau}.$$
--
--   **Formalization note.** The decryption oracle rejects inputs outside GCM's domain ($1 \le |N| \le 2^{64} - 1$, $|A| \le 2^{64} - 1$, $|C| \le 128(2^{32} - 2)$), reading p. 3's "the symbol $\bot$ indicating that the inputs are invalid" as NIST SP 800-38D's decryption does. Without the check the statement is false: a decryption nonce $0^{128 + 2^{64}}$ has the same GHASH as the encryption nonce $0^{128}$, because GHASH encodes nonce lengths in 64 bits.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 12, Theorem 2, with the Case (C) term of (31), p. 26

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem theorem_2_v2 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) :
    advAuth τ randPerm A ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) / 2 ^ 128 +
        q' * (ℓN + 1) / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by sorry

end IOM

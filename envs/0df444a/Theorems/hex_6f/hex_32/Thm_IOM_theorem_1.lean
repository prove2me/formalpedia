-- Prove2me | Theorems.hex_6f.hex_32.Thm_IOM_theorem_1
-- name    : IOM.theorem_1
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:58:00.631951+00:00
-- url     : https://prove2.me/theorems/6f322e70-62bf-556a-9e7c-4977ebf7e5ae
-- title:
--   Theorem 1 — GCM's privacy bound
-- statement:
--   “Theorem 1. Let $\mathrm{Perm}(n)$ and $\tau$ be the parameters of GCM. Then for any $\mathcal{A}$ that makes at most $q$ queries, where the total plaintext length is at most $\sigma$ blocks and the maximum nonce length is at most $\ell_N$ blocks, $\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[\mathrm{Perm}(n),\tau]}(\mathcal{A}) \leq \frac{0.5(\sigma + q + 1)^2}{2^n} + \frac{2^{22} q (\sigma + q)(\ell_N + 1)}{2^n}$.” (Iwata–Ohashi–Minematsu, p. 11.)
--
--   Formally: let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary, an interaction tree, every path of which is finite, that queries $(N, A, M)$, draws random numbers and outputs a bit. Suppose that on every path, whatever the replies, $\mathcal{A}$ makes at most $q$ queries, the total plaintext length $|M_1|_{128} + \cdots + |M_q|_{128}$ is at most $\sigma$, every nonce has $|N_i|_{128} \le \ell_N$, no nonce is repeated, and every query is in GCM's domain ($1 \le |N| \le 2^{64} - 1$, $|A| \le 2^{64} - 1$, $|M| \le 128(2^{32} - 2)$). Then
--   $$\Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_P} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1] \le \frac{0.5(\sigma + q + 1)^2}{2^{128}} + \frac{2^{22} q (\sigma + q)(\ell_N + 1)}{2^{128}},$$
--   where $P$ is a uniformly random permutation of 128-bit blocks, $\mathrm{GCM}\text{-}\mathcal{E}_P$ answers $(N, A, M)$ with GCM's encryption under $P$ with tag length $\tau$, and $\text{\textdollar}$ answers with $|M| + \tau$ uniformly random bits.
--
--   **Formalization note.** $n = 128$, the block length GCM fixes (the field and the constant $2^{22}$ are specific to it); the conditions that $\mathcal{A}$ is nonce-respecting and stays in GCM's domain are the paper's standing assumptions (pp. 3–4).
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 11, Theorem 1

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem theorem_1 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) :
    advPriv τ randPerm A ≤
      0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * q * (σ + q) * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM

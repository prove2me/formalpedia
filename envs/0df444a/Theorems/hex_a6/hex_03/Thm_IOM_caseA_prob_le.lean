-- Prove2me | Theorems.hex_a6.hex_03.Thm_IOM_caseA_prob_le
-- name    : IOM.caseA_prob_le
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:25:02.864815+00:00
-- url     : https://prove2.me/theorems/a6032f9d-be0c-58c8-a09d-343bb466b84e
-- title:
--   Appendix D, Case (A) — a counter hits 0^n with probability at most (ℓ_N + 1)/2^n
-- statement:
--   Let $N$ be a nonce in GCM's domain ($1 \le |N| \le 2^{64} - 1$) with $|N|_{128} \le \ell_N$, and let $0 \le j \le 2^{32} - 2$. Let $I[0]$ be GCM's initial counter for $N$ under the hash key $L$: $N \,\|\, 0^{31}1$ if $|N| = 96$, and $\mathsf{GHASH}_L(\varepsilon, N)$ otherwise. Then, for $L$ uniform on 128-bit blocks:
--   1. if $|N| \ne 96$, $\Pr_L[\mathsf{inc}^j(I[0]) = 0^{128}] \le (\ell_N + 1)/2^{128}$;
--   2. if $|N| = 96$, $\Pr_L[\mathsf{inc}^j(I[0]) = 0^{128}] = 0$.
--
--   **Formalization note.** The bound $j \le 2^{32} - 2$ is the range of the block index, $j \le m_i \le 2^{32} - 2$, which the case leaves implicit; the 96-bit case uses it, since the low 32 bits of $\mathsf{inc}^j(N \,\|\, 0^{31}1)$ are $\mathsf{str}_{32}(1 + j \bmod 2^{32})$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 23, Appendix D, Case (A)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem caseA_prob_le (N : Bits) (hN : ValidNonce N) (ℓN j : ℕ) (hℓ : blockLen 128 N ≤ ℓN)
    (hj : j ≤ 2 ^ 32 - 2) :
    (N.length ≠ 96 → probL (fun L => inc^[j] (initCounter L N) = 0) ≤ (ℓN + 1) / 2 ^ 128) ∧
    (N.length = 96 → probL (fun L => inc^[j] (initCounter L N) = 0) = 0) := by sorry

end IOM

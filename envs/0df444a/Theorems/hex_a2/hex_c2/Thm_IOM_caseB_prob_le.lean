-- Prove2me | Theorems.hex_a2.hex_c2.Thm_IOM_caseB_prob_le
-- name    : IOM.caseB_prob_le
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:31:28.356869+00:00
-- url     : https://prove2.me/theorems/a2c282ec-d413-5c84-92bc-b6ac13f659ab
-- title:
--   Appendix D, Case (B) — two counters collide with probability at most 2^22(ℓ_N + 1)/2^n
-- statement:
--   Let $N \ne N'$ be nonces in GCM's domain ($1 \le |N|, |N'| \le 2^{64} - 1$) with $|N|_{128}, |N'|_{128} \le \ell_N$, and let $0 \le j, j' \le 2^{32} - 2$. Let $I[0]$ and $I'[0]$ be GCM's initial counters for $N$ and $N'$ under the hash key $L$ ($N \,\|\, 0^{31}1$ if $|N| = 96$, $\mathsf{GHASH}_L(\varepsilon, N)$ otherwise). Write $p = \Pr_L[\mathsf{inc}^j(I[0]) = \mathsf{inc}^{j'}(I'[0])]$, for $L$ uniform on 128-bit blocks. Then:
--   1. if $|N| = |N'| = 96$, $p = 0$;
--   2. if $|N| \ne 96$ and $|N'| = 96$, $p \le (\ell_N + 1)/2^{128}$;
--   3. if $|N| = 96$ and $|N'| \ne 96$, $p \le (\ell_N + 1)/2^{128}$;
--   4. in every case, $p \le 2^{22}(\ell_N + 1)/2^{128}$.
--
--   **Formalization note.** The bound $j, j' \le 2^{32} - 2$ is the range of the block indices, which the case analysis leaves implicit.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 23, Appendix D, Case (B)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem caseB_prob_le (N N' : Bits) (hne : N ≠ N') (hN : ValidNonce N) (hN' : ValidNonce N')
    (ℓN j j' : ℕ) (hℓ : blockLen 128 N ≤ ℓN) (hℓ' : blockLen 128 N' ≤ ℓN)
    (hj : j ≤ 2 ^ 32 - 2) (hj' : j' ≤ 2 ^ 32 - 2) :
    (N.length = 96 → N'.length = 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) = 0) ∧
    (N.length ≠ 96 → N'.length = 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128) ∧
    (N.length = 96 → N'.length ≠ 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128) ∧
    probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤
      2 ^ 22 * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM

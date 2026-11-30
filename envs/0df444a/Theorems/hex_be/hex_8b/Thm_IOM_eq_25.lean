-- Prove2me | Theorems.hex_be.hex_8b.Thm_IOM_eq_25
-- name    : IOM.eq_25
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:42:29.914165+00:00
-- url     : https://prove2.me/theorems/be8b8426-a5cf-4e8e-903d-1590ba4b63f2
-- title:
--   Appendix D, eq. (25) — Pr[bad with Case (A)] ≤ (σ + q)(ℓ_N + 1)/2^n
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary that on every path makes at most $q$ queries, with total plaintext length at most $\sigma$ blocks and every nonce at most $\ell_N$ blocks long, never repeats a nonce, and keeps every query in GCM's domain. Run $\mathcal{A}$ with Game $G_0$ (Fig. 6, without the boxed statements). Then the probability that, at the end of the run, $\mathsf{bad}$ is set and Case (A) holds, i.e. some counter $I_i[j]$ ($1 \le i \le q$, $0 \le j \le m_i$) of some query equals $0^{128}$, is at most $(\sigma + q)(\ell_N + 1)/2^{128}$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 23, Appendix D, eq. (25)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_25 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) :
    prG0 τ A (fun s => s.bad = true ∧ s.CaseA) ≤ (σ + q) * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM

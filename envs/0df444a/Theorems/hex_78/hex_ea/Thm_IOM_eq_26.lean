-- Prove2me | Theorems.hex_78.hex_ea.Thm_IOM_eq_26
-- name    : IOM.eq_26
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:50:53.237429+00:00
-- url     : https://prove2.me/theorems/78ea4ed1-a156-4906-8f4e-bb31d1eed8f3
-- title:
--   Appendix D, eq. (26) — Pr[bad with Case (B)] ≤ 2^22(q − 1)(σ + q)(ℓ_N + 1)/2^n
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary that on every path makes at most $q$ queries, with total plaintext length at most $\sigma$ blocks and every nonce at most $\ell_N$ blocks long, never repeats a nonce, and keeps every query in GCM's domain. Run $\mathcal{A}$ with Game $G_0$ (Fig. 6, without the boxed statements). Then the probability that, at the end of the run, $\mathsf{bad}$ is set and Case (B) holds, i.e. some counter of a query equals some counter of an earlier query ($I_i[j] = I_{i'}[j']$ with $i' < i$), is at most
--   $$\frac{2^{22}(q - 1)(\sigma + q)(\ell_N + 1)}{2^{128}},$$
--   with $q - 1$ truncated at $0$.
--
--   **Formalization note.** For $q = 0$ the printed $(q - 1)$ is negative and the printed bound is negative, while the probability is $0$; the statement truncates $q - 1$ at $0$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 24, Appendix D, eq. (26)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_26 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) :
    prG0 τ A (fun s => s.bad = true ∧ s.CaseB) ≤
      2 ^ 22 * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM

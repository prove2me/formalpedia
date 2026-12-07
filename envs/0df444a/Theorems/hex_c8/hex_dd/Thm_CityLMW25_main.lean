-- Prove2me | Theorems.hex_c8.hex_dd.Thm_CityLMW25_main
-- name    : CityLMW25.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:49:02.91571+00:00
-- url     : https://prove2.me/theorems/c8ddd4c9-9938-56d8-9457-e96e33d7e499
-- title:
--   Black-box crypto is useless for passive-server DEPIR
-- statement:
--   Let $S$ be a two-round passive-server SK-DEPIR relative to a crypto oracle $x\mapsto\mathrm{run}_R(B(x))$, with $R:D\to\{0,1\}$ uniform and each $B(x)$ making at most $t_B$ calls to $R$. Suppose $N\ge1$, locality $\ell\le N/20$, and key generation, preprocessing and each query make at most $t_K,t_P,t_Q$ oracle calls. If $S$ is $\tfrac1{20}$-correct and $B_q$-query $\tfrac1{200}$-secure, then
--   $$B_q\ \le\ 200\Bigl(\log_2|K|+\bigl(t_Bt_K+40\,N\,(t_Bt_Q)^2\,(t_Bt_P)\bigr)\log_2(2|D|+1)\Bigr).$$
--   So no such scheme with polynomial key size and query complexity is secure for an unbounded polynomial number of queries (LMW25 Cor 5.2).
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **Black-box crypto is useless for two-round passive-server SK-DEPIR (LMW25 Cor 5.2),
concrete form.** Let `S` be a two-round passive-server SK-DEPIR relative to a crypto oracle
`x ↦ (B x).run R` (`R : D → Bool` uniform, `B` making at most `tB` calls to `R`), with `N ≥ 1`,
locality `ℓ ≤ N/20`, correctness error `≤ 1/20`, and at most `tK`, `tP`, `tQ` oracle calls in key
generation, preprocessing and each query. If `S` is `Bq`-query `1/200`-secure against unbounded
adversaries without oracle access, then
`Bq ≤ 200 (log₂ |K| + (tB tK + 40 N (tB tQ)² (tB tP)) log₂ (2|D| + 1))`. -/
theorem main {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) {tB tK tP tQ Bq : ℕ}
    (hB : ∀ x, (B x).QB tB) (hq : S.QBounds tK tP tQ)
    (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct B (1 / 20)) (hs : S.Secure B Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * (Real.logb 2 (Fintype.card S.K) +
      ((tB * tK : ℕ) + 40 * N * ((tB * tQ : ℕ) : ℝ) ^ 2 * (tB * tP : ℕ)) *
        Real.logb 2 (2 * Fintype.card D + 1)) := by
  sorry

end CityLMW25

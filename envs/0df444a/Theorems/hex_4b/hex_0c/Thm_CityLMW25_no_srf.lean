-- Prove2me | Theorems.hex_4b.hex_0c.Thm_CityLMW25_no_srf
-- name    : CityLMW25.no_srf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:48:49.766035+00:00
-- url     : https://prove2.me/theorems/4b0cb738-47ae-54b3-907b-275a4199ff4e
-- title:
--   No passive-server SRF-DEPIR
-- statement:
--   Let $S$ be a two-round passive-server SK-DEPIR in the secret random function model $R:D\to\{0,1\}$ with $N\ge1$, locality $\ell\le N/20$, and at most $t_K,t_P,t_Q$ calls to $R$ in key generation, preprocessing and each query. If $S$ is $\tfrac1{20}$-correct and $B_q$-query $\tfrac1{200}$-secure, then
--   $$B_q\ \le\ 200\Bigl(\log_2|K|+\bigl(t_K+40\,N\,t_Q^2\,t_P\bigr)\log_2(2|D|+1)\Bigr).$$
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **No two-round passive-server SRF-DEPIR (LMW25 Thm 5.1), concrete form.** Let `S` be a
two-round passive-server SK-DEPIR in the secret random function model `R : D → Bool`, with
`N ≥ 1`, locality `ℓ ≤ N/20`, correctness error `≤ 1/20`, and at most `tK`, `tP`, `tQ` calls
to `R` in key generation, preprocessing and each query. If `S` is `Bq`-query `1/200`-secure
against unbounded adversaries without access to `R`, then
`Bq ≤ 200 (log₂ |K| + (tK + 40 N tQ² tP) log₂ (2|D| + 1))`.
So no such scheme is secure for an unbounded polynomial number of queries. -/
theorem no_srf {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ D Bool) {tK tP tQ Bq : ℕ} (hq : S.QBounds tK tP tQ)
    (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct (srfOracle D) (1 / 20)) (hs : S.Secure (srfOracle D) Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * (Real.logb 2 (Fintype.card S.K) +
      ((tK : ℝ) + 40 * N * (tQ : ℝ) ^ 2 * tP) * Real.logb 2 (2 * Fintype.card D + 1)) := by
  sorry

end CityLMW25

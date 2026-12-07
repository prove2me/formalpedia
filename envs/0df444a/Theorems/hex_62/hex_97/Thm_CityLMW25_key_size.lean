-- Prove2me | Theorems.hex_62.hex_97.Thm_CityLMW25_key_size
-- name    : CityLMW25.key_size
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:47:27.96832+00:00
-- url     : https://prove2.me/theorems/6297177b-a894-5106-a35a-94729d9498c0
-- title:
--   Query keys must grow with the number of queries
-- statement:
--   Let $S$ be a split-key scheme that is $B_q$-query $\delta$-secure. Then for every database $db$ and all indices $i_0,i_1$, writing $\Delta=\mathrm{pkDist}(db,i_0,i_1)$,
--   $$\Bigl(1-\delta-h\bigl(\tfrac{1-\Delta}{2}\bigr)\Bigr)\,B_q\ \le\ \log_2|K_q|.$$
--
--   **Formalization Note** CHR17 and LMW25 have the factor $1-2B\delta$ (via the Bellare–Tessaro–Vardy bound); a chain rule for mutual information gives $1-\delta$.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **Query keys must be long (CHR17 Thm 3; LMW25 Lemma 5.8).** If a split-key scheme is
`Bq`-query statistically `δ`-secure, then for every database `db` and indices `i₀, i₁`, with
`Δ = pkDist db i₀ i₁` the public-key distinguishing distance,
`log₂ |K_qry| ≥ (1 - δ - h((1 - Δ)/2)) · Bq`. -/
theorem key_size {N M ℓ : ℕ} (S : SplitScheme N M ℓ) {Bq : ℕ} {δ : ℝ} (hs : S.SKSecure Bq δ)
    (db : Fin N → Bool) (i₀ i₁ : Fin N) :
    (1 - δ - hb ((1 - S.pkDist db i₀ i₁) / 2)) * Bq ≤ Real.logb 2 (Fintype.card S.Kq) := by
  sorry

end CityLMW25

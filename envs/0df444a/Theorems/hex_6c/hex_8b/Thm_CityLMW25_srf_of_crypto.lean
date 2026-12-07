-- Prove2me | Theorems.hex_6c.hex_8b.Thm_CityLMW25_srf_of_crypto
-- name    : CityLMW25.srf_of_crypto
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:48:38.679795+00:00
-- url     : https://prove2.me/theorems/6c8be348-98f0-50c0-a51e-bb3db1875e01
-- title:
--   Compiling out a crypto oracle
-- statement:
--   Let $S$ be a two-round passive-server SK-DEPIR relative to a crypto oracle $x\mapsto\mathrm{run}_R(B(x))$, where every $B(x)$ makes at most $t_B$ calls to $R:D\to\{0,1\}$, and let $S$ make at most $t_K,t_P,t_Q$ oracle calls in key generation, preprocessing and each query. Then there is a two-round passive-server SRF-DEPIR $T$ with the same $N,M,\ell$ such that
--   1. $T$ makes at most $t_Bt_K$, $t_Bt_P$, $t_Bt_Q$ calls to $R$;
--   2. $|K^T|=|K^S|$;
--   3. if $S$ is $\varepsilon$-correct, so is $T$;
--   4. if $S$ is $B_q$-query $\delta$-secure, so is $T$.
--
--   **Formalization Note** Since adversaries have no oracle access here, this is the inlining step only.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **Compiling out a crypto oracle (LMW25 Lemma 4.5).** Let `S` be a two-round passive-server
SK-DEPIR relative to the crypto oracle `x ↦ (B x).run R`, where the oracle program `B` makes at
most `tB` calls to `R : D → Bool`. Then there is a two-round passive-server SRF-DEPIR with the
same `N`, `M`, `ℓ`, a key type of the same size, query bounds multiplied by `tB`, and at least
the same correctness and `Bq`-query security. -/
theorem srf_of_crypto {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) {tB tK tP tQ : ℕ}
    (hB : ∀ x, (B x).QB tB) (hq : S.QBounds tK tP tQ) :
    ∃ T : OScheme N M ℓ D Bool,
      T.QBounds (tB * tK) (tB * tP) (tB * tQ) ∧
      Fintype.card T.K = Fintype.card S.K ∧
      (∀ ε : ℝ, S.Correct B ε → T.Correct (srfOracle D) ε) ∧
      ∀ (Bq : ℕ) (δ : ℝ), S.Secure B Bq δ → T.Secure (srfOracle D) Bq δ := by
  sorry

end CityLMW25

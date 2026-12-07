-- Prove2me | Theorems.hex_54.hex_f9.Thm_CityLMW25_pk_locality
-- name    : CityLMW25.pk_locality
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:47:15.947581+00:00
-- url     : https://prove2.me/theorems/54f90a15-84a6-5da1-8575-e5cc541d407d
-- title:
--   Statistically secure public-key DEPIR reads almost everything
-- statement:
--   Let $S$ be a split-key scheme and $\varepsilon,\delta\ge0$ with $\varepsilon+\delta\le\tfrac12$. If $S$ is $\varepsilon$-correct and $\delta$-secure when $sk_{qry}$ is published ($\mathrm{pkDist}(db,i_0,i_1)\le\delta$ for all $db,i_0,i_1$), then its locality satisfies
--   $$\ell\ \ge\ \bigl(1-h(\varepsilon+\delta)\bigr)\,N.$$
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **Statistically secure public-key DEPIR reads almost everything (CHR17 Thm 2;
LMW25 Lemma 5.10).** If a split-key scheme is `ε`-correct and `δ`-secure even when `sk_qry` is
published, with `ε + δ ≤ 1/2`, then its locality satisfies `ℓ ≥ (1 - h(ε + δ)) N`. -/
theorem pk_locality {N M ℓ : ℕ} (S : SplitScheme N M ℓ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : ε + δ ≤ 1 / 2) (hc : S.Correct ε) (hs : S.PKSecure δ) :
    (1 - hb (ε + δ)) * N ≤ ℓ := by
  sorry

end CityLMW25

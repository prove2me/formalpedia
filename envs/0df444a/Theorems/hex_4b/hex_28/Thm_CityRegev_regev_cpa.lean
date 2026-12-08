-- Prove2me | Theorems.hex_4b.hex_28.Thm_CityRegev_regev_cpa
-- name    : CityRegev.regev_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:11.649171+00:00
-- url     : https://prove2.me/theorems/4b287791-1cd1-5cf5-beb1-3b249421a974
-- title:
--   IND-CPA security of Regev encryption from decision LWE
-- statement:
--   Let $q\ge1$, $n,m\ge0$, $\chi$ a sampler on $\mathbb{Z}_q$. For every adversary $\mathcal{A}$ against Regev encryption with parameters $(n,m,\chi)$, $$\mathrm{Adv}^{\mathrm{cpa}}(\mathcal{A})\le 2\,\mathrm{Adv}^{\mathrm{lwe}}_{n,m,\mathrm{unif},\chi}(\mathtt{regevRed}\ \mathcal{A})+\sqrt{q^{n+1}/2^m},$$ where $\mathrm{Adv}^{\mathrm{cpa}}(\mathcal{A})=|\Pr[\mathcal{A}(pk,\mathrm{Enc}(pk,1))=1]-\Pr[\mathcal{A}(pk,\mathrm{Enc}(pk,0))=1]|$, the LWE instance has dimension $n$, $m$ samples, uniform secret and errors from $\chi$, and `regevRed` $\mathcal{A}$ is the fixed distinguisher of the definitions file: it uses its challenge $(A,b)$ as public key, encrypts a random bit, runs $\mathcal{A}$ once and outputs whether $\mathcal{A}$ guessed the bit.
-- source:
--   cf. O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (security of the cryptosystem) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- IND-CPA security of Regev encryption (cf. Regev 2005): for every adversary `A`,
`Adv^cpa(A) ≤ 2·Adv^lwe_{n,m,χ}(regevRed A) + √(q^(n+1) / 2^m)`, where `regevRed A` is the
fixed reduction of the definitions file. -/
theorem regev_cpa {q : ℕ} [NeZero q] (n m : ℕ) (χ : Samp q)
    (A : CPAAdv (PKmn q n m) (CTk q n)) :
    advCPA (regev n m χ) A ≤
      2 * advLWE (Samp.unif q) χ (regevRed A) + Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ m) := by
  sorry

end CityRegev

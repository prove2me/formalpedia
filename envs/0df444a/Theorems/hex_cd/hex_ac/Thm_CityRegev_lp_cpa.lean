-- Prove2me | Theorems.hex_cd.hex_ac.Thm_CityRegev_lp_cpa
-- name    : CityRegev.lp_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:08.133361+00:00
-- url     : https://prove2.me/theorems/cdacdae1-0eca-578c-b277-8f9356d3322d
-- title:
--   IND-CPA security of Lindner–Peikert encryption from two normal-form LWE instances
-- statement:
--   Let $q\ge1$, $n,m\ge0$, $\chi_k,\chi_e$ samplers on $\mathbb{Z}_q$. For every adversary $\mathcal{A}$ against Lindner–Peikert encryption with parameters $(n,m,\chi_k,\chi_e)$, $$\mathrm{Adv}^{\mathrm{cpa}}(\mathcal{A})\le 2\,\mathrm{Adv}^{\mathrm{lwe}}_{n,m,\chi_k,\chi_k}(\mathtt{lpRed1}\ \chi_e\ \mathcal{A})+2\,\mathrm{Adv}^{\mathrm{lwe}}_{m,n+1,\chi_e,\chi_e}(\mathtt{lpRed2}\ \mathcal{A}).$$ The first instance has dimension $n$ and $m$ samples with secret and errors from $\chi_k$; the second has dimension $m$ and $n+1$ samples with secret and errors from $\chi_e$. `lpRed1` and `lpRed2` are the fixed distinguishers of the definitions file; each runs $\mathcal{A}$ once on a random bit and outputs whether $\mathcal{A}$ guessed it.
-- source:
--   cf. R. Lindner, C. Peikert, Better key sizes (and attacks) for LWE-based encryption, CT-RSA 2011, https://eprint.iacr.org/2010/613 (security of the cryptosystem) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- IND-CPA security of Lindner–Peikert encryption (cf. Lindner–Peikert 2011): for
every adversary `A`,
`Adv^cpa(A) ≤ 2·Adv^lwe_{n,m,χk,χk}(lpRed1 χe A) + 2·Adv^lwe_{m,n+1,χe,χe}(lpRed2 A)`,
two normal-form decision-LWE advantages of the fixed reductions of the definitions file. -/
theorem lp_cpa {q : ℕ} [NeZero q] (n m : ℕ) (χk χe : Samp q)
    (A : CPAAdv (PKmn q n m) (CTk q n)) :
    advCPA (lp n m χk χe) A ≤
      2 * advLWE χk χk (lpRed1 χe A) + 2 * advLWE χe χe (lpRed2 A) := by sorry

end CityRegev

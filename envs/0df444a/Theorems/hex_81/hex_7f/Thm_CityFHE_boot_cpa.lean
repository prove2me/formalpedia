-- Prove2me | Theorems.hex_81.hex_7f.Thm_CityFHE_boot_cpa
-- name    : CityFHE.boot_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:24:30.783869+00:00
-- url     : https://prove2.me/theorems/817f0634-6073-5c35-8b2f-52ac96190a13
-- title:
--   Circular security makes bootstrapped FHE IND-CPA secure
-- statement:
--   For every homomorphic bit-encryption scheme $E$, every $k$ and every $k$-bit IND-CPA adversary $A$ against the bootstrapped scheme $\mathsf{boot}(E)$ (public key $(\mathsf{pk},\mathrm{Enc}_{\mathsf{pk}}(\mathsf{sk}))$),
--   $$\mathrm{Adv}^{\mathrm{cpa},k}_{\mathsf{boot}(E)}(A)\ \le\ \mathrm{Adv}^{\mathrm{circ}}_E\bigl(\mathsf{circRed}(A,0)\bigr)+\mathrm{Adv}^{\mathrm{circ}}_E\bigl(\mathsf{circRed}(A,1)\bigr)+\mathrm{Adv}^{\mathrm{cpa},k}_E\bigl(\mathsf{bootRed0}(A)\bigr).$$
--   The reductions are fixed in the definition file and use $A$ as a black box: $\mathsf{circRed}(A,b)$ runs $A$ on its challenge ciphertexts as the evaluation key with $A$'s challenge bit fixed to $b$, and $\mathsf{bootRed0}(A)$ runs $A$ with an encryption of $0^\ell$ in place of the evaluation key.
-- source:
--   C. Gentry, Fully Homomorphic Encryption Using Ideal Lattices, STOC 2009, https://doi.org/10.1145/1536414.1536440 (bootstrappable encryption); C. Gentry, A Fully Homomorphic Encryption Scheme, PhD thesis, Stanford 2009, https://crypto.stanford.edu/craig/craig-thesis.pdf (Chapter 4, bootstrappable encryption)

import Definitions.hex_8d.hex_13.Def_CityFHE

namespace CityFHE

/-- **Circular security makes the bootstrapped scheme IND-CPA.** For every `k`-bit IND-CPA
adversary `A` against `boot E`, its advantage is at most the circular-security advantages of
`circRed E A false` and `circRed E A true` plus the IND-CPA advantage of `bootRed0 E A`
against `E`. -/
theorem boot_cpa (E : HE) {k : ℕ} (A : CPAAdv (boot E).PK (boot E).CT k) :
    advCPA (boot E) k A ≤
      advCirc E (circRed E A false) + advCirc E (circRed E A true) +
        advCPA E.toPKE k (bootRed0 E A) := by sorry

end CityFHE

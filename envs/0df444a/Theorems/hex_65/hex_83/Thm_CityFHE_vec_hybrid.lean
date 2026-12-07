-- Prove2me | Theorems.hex_65.hex_83.Thm_CityFHE_vec_hybrid
-- name    : CityFHE.vec_hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:24:31.933214+00:00
-- url     : https://prove2.me/theorems/6583f24f-d8bd-5775-aa27-c110e0619e46
-- title:
--   Multi-bit IND-CPA from one-bit IND-CPA
-- statement:
--   For every bit-encryption scheme $P$, every $k$ and every $k$-bit IND-CPA adversary $A$,
--   $$\mathrm{Adv}^{\mathrm{cpa},k}_P(A)\ \le\ \sum_{i<k}\mathrm{Adv}^{\mathrm{cpa},1}_P\bigl(\mathsf{vecRed}(A,i)\bigr),$$
--   where $\mathsf{vecRed}(A,i)$ is the fixed hybrid reduction that places its own one-bit challenge at position $i$, encrypts $m_1$ at positions $<i$ and $m_0$ at positions $>i$ with its own coins.
-- source:
--   C. Gentry, Fully Homomorphic Encryption Using Ideal Lattices, STOC 2009, https://doi.org/10.1145/1536414.1536440 (bootstrappable encryption); C. Gentry, A Fully Homomorphic Encryption Scheme, PhD thesis, Stanford 2009, https://crypto.stanford.edu/craig/craig-thesis.pdf (Chapter 4, bootstrappable encryption)

import Definitions.hex_8d.hex_13.Def_CityFHE

namespace CityFHE

/-- **Multi-bit IND-CPA from one-bit IND-CPA.** The `k`-bit IND-CPA advantage of `A` is at most
the sum over positions `i` of the one-bit IND-CPA advantages of the hybrid reductions
`vecRed P A i`. -/
theorem vec_hybrid (P : PKE) {k : ℕ} (A : CPAAdv P.PK P.CT k) :
    advCPA P k A ≤ ∑ i : Fin k, advCPA P 1 (vecRed P A i) := by sorry

end CityFHE

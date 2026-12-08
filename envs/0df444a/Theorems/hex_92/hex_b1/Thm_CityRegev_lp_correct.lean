-- Prove2me | Theorems.hex_92.hex_b1.Thm_CityRegev_lp_correct
-- name    : CityRegev.lp_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:10.89495+00:00
-- url     : https://prove2.me/theorems/92b14e0c-fd6a-5f9c-92b4-e3413923427b
-- title:
--   Perfect correctness of Lindner–Peikert encryption for bounded errors
-- statement:
--   Let $q\ge1$, $n,m,B_k,B_e\ge0$, and let $\chi_k,\chi_e$ be samplers on $\mathbb{Z}_q$ whose samples have absolute value at most $B_k$ and $B_e$. If $2B_e((m+n)B_k+1)<\lfloor q/2\rfloor$, then the Lindner–Peikert scheme ($sk=s\gets\chi_k^n$, $pk=(A,As+e)$ with $e\gets\chi_k^m$; ciphertext $(r^{\top}A+e_1,\langle r,b\rangle+e_2+\mu\lfloor q/2\rfloor)$ with $r\gets\chi_e^m$, $e_1\gets\chi_e^n$, $e_2\gets\chi_e$) decrypts correctly for all coins and both bits.
--
--   **Formalization Note.** Worst-case form over the supports, in place of the Gaussian tail bound of the paper.
-- source:
--   cf. R. Lindner, C. Peikert, Better key sizes (and attacks) for LWE-based encryption, CT-RSA 2011, https://eprint.iacr.org/2010/613 (correctness; here in worst-case form) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- Correctness of Lindner–Peikert encryption (cf. Lindner–Peikert 2011; worst-case
form): if key-generation samples are bounded by `Bk`, encryption samples by `Be`, and
`2·Be·((m+n)·Bk + 1) < ⌊q/2⌋`, decryption is correct for all coins. -/
theorem lp_correct {q : ℕ} [NeZero q] (n m Bk Be : ℕ) (χk χe : Samp q)
    (hk : χk.Bdd Bk) (he : χe.Bdd Be) (hB : 2 * (Be * ((m + n) * Bk + 1)) < q / 2) :
    (lp n m χk χe).Correct := by sorry

end CityRegev

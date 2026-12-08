-- Prove2me | Theorems.hex_d9.hex_b0.Thm_CityRegev_dual_correct
-- name    : CityRegev.dual_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:12.353387+00:00
-- url     : https://prove2.me/theorems/d9b0cda3-0da9-5a5a-ac8e-95fdee19aadb
-- title:
--   Perfect correctness of dual Regev encryption for bounded errors
-- statement:
--   Let $q\ge1$, $n,m,B\ge0$ and let $\chi$ be a sampler on $\mathbb{Z}_q$ with $|e|\le B$ for every sample $e$. If $2(m+1)B<\lfloor q/2\rfloor$, then the dual Regev scheme ($sk=e\in\{0,1\}^m$, $pk=(A,u=e^{\top}A)$, ciphertext $(As+x,\langle u,s\rangle+x^{\prime}+\mu\lfloor q/2\rfloor)$ with $x\gets\chi^m$, $x^{\prime}\gets\chi$) decrypts correctly for all key coins, all encryption coins and both bits.
--
--   **Formalization Note.** Worst-case form over the support of $\chi$; the secret key is a uniform binary vector.
-- source:
--   cf. C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (dual cryptosystem; here with binary secret keys and worst-case error bound) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- Correctness of dual Regev encryption (cf. Gentry–Peikert–Vaikuntanathan 2008;
worst-case form, binary secret keys): if every error sample has absolute value at most `B`
and `2·(m+1)·B < ⌊q/2⌋`, decryption is correct for all coins. -/
theorem dual_correct {q : ℕ} [NeZero q] (n m B : ℕ) (χ : Samp q) (hχ : χ.Bdd B)
    (hB : 2 * ((m + 1) * B) < q / 2) : (dualRegev n m χ).Correct := by sorry

end CityRegev

-- Prove2me | Theorems.hex_71.hex_94.Thm_CommutativeRankNC_Approximation_Aux_lemma_2_1_algebra
-- name    : CommutativeRankNC.Approximation.Aux.lemma_2_1_algebra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:43.934407+00:00
-- url     : https://prove2.me/theorems/7194335e-99df-56b4-9f13-b5a3eb147bb3
-- title:
--   Lemma 2.1 (algebraic part): the trial-division field polynomial
-- statement:
--   This is the algebraic content of Lemma 2.1, separated from its circuit clause.
--
--   For $m\ge2$ let $r=\lceil\log_2 m\rceil$ and $q=2^r$. Let $f\in\mathbb F_2[z]$ be the first monic polynomial of degree $r$ (in the binary order of its lower coefficients) that has no monic divisor $h$ with $1\le\deg h\le\lfloor r/2\rfloor$. Then:
--
--   1. $f$ is monic;
--   2. $\deg f=r$;
--   3. $f$ is irreducible over $\mathbb F_2$;
--   4. for every nonzero field element $a\in\mathbb F_q=\mathbb F_2[z]/(f)$ (coded by an integer $0<a<q$ whose bits are the coefficients of its reduced representative), the exhaustive inverse search returns an element $a^{-1}$ with $a\cdot a^{-1}=1$.
--
--   These facts make the bit-coded arithmetic a genuine field of order $q$, which is the basis of the 4-wise independent sign family.
--
--   **Formalization Note** `fieldPolynomial`, `fieldMul`, `fieldInv` are the mission definitions; the search is `fieldPolynomialCode`.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Lemma 2.1, p.9 (proof p.9)

import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes

namespace CommutativeRankNC.Approximation

theorem Aux.lemma_2_1_algebra (m : ℕ) (hm : 2 ≤ m) :
    (fieldPolynomial m).Monic ∧
    (fieldPolynomial m).natDegree = fieldDegree m ∧
    Irreducible (fieldPolynomial m) ∧
    (∀ a < fieldCard m, a ≠ 0 → fieldMul m a (fieldInv m a) = 1) := by sorry

end CommutativeRankNC.Approximation

-- Prove2me | Theorems.hex_c1.hex_98.Thm_DiazModulus_dalag_prop_12_2_second
-- name    : DiazModulus.dalag_prop_12_2_second
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-30T06:46:57.829081+00:00
-- url     : https://prove2.me/theorems/c1987265-f11e-5f8a-9937-d067d3301c23
-- title:
--   Waldschmidt 2000 (DALAG), second proof of Prop. 12.2: if #k > r, the maximal rank of span(Mᵢ), and x is alg. indep., Σ xᵢMᵢ is k-equivalent to (A B; C 0) with A regular r × r
-- statement:
--   Let $k$ and $K$ be fields with $K$ a $k$-algebra (for example $k \subseteq K$). Let $x_1, \dots, x_n \in K$ be algebraically independent over $k$, let $M_1, \dots, M_n$ be $s \times t$ matrices with entries in $k$, and let $M = x_1 M_1 + \dots + x_n M_n$. Let $T$ be the $k$-vector space spanned by $M_1, \dots, M_n$, and let $N \in T$ have maximal rank in $T$: $\operatorname{rk} A \le \operatorname{rk} N$ for every $A \in T$. Assume that $k$ has more than $\operatorname{rk} N$ elements ($\operatorname{rk} N < |k|$ as cardinals); this holds whenever $k$ is infinite. Put $r = \operatorname{rk} N$. Then there are invertible matrices $P \in \mathrm{GL}_s(k)$ and $Q \in \mathrm{GL}_t(k)$ such that, with $P$ and $Q$ read in $K$,
--   $$PMQ = \begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$$
--   with $A$ an invertible $r \times r$ matrix: $(PMQ)_{ij} = 0$ whenever $i > r$ and $j > r$ (rows and columns numbered from $1$), and the upper left $r \times r$ block of $PMQ$ is invertible.
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, Prop. 12.2 (p. 419), by its second proof (p. 424), which assumes k infinite, in the form that proof gives: the size r of the block A is the maximal rank of a matrix in the k-span of M₁, …, Mₙ. Here with 'k infinite' replaced by 'k has more than r elements', r = rank N, which is what the proof uses, through Prop. 12.5 in matrix form (DiazModulus.dalag_prop_12_5_matrix), and which holds for every infinite k. Prop. 12.2 for any field, with no control of r, is DiazModulus.dalag_prop_12_2, by the inductive proof of pp. 420–422. As printed: PNQ = (I_r 0; 0 0); every PMᵢQ has a zero lower-right block; A is the value at x of the polynomial matrix Σ Xᵢ Aᵢ, whose value at the coefficients of N in the Mᵢ is I_r, so det A ≠ 0. Proved from DiazModulus.matrix_exists_rank_normal_form and DiazModulus.dalag_prop_12_5_matrix. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_prop_12_2_second {k K : Type*} [Field k] [Field K] [Algebra k K] {n s t : ℕ}
    (x : Fin n → K) (hx : AlgebraicIndependent k x) (Mc : Fin n → Matrix (Fin s) (Fin t) k)
    (M : Matrix (Fin s) (Fin t) K) (hMN : M = ∑ l, x l • (Mc l).map (algebraMap k K))
    (N : Matrix (Fin s) (Fin t) k) (hN : N ∈ Submodule.span k (Set.range Mc))
    (hmax : ∀ A ∈ Submodule.span k (Set.range Mc), A.rank ≤ N.rank)
    (hk : (N.rank : Cardinal) < Cardinal.mk k) :
    ∃ (r : ℕ) (hrs : r ≤ s) (hrt : r ≤ t) (P : Matrix (Fin s) (Fin s) k)
        (Q : Matrix (Fin t) (Fin t) k), r = N.rank ∧ IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j = 0) ∧
        IsUnit ((P.map (algebraMap k K) * M * Q.map (algebraMap k K)).submatrix
          (Fin.castLE hrs) (Fin.castLE hrt)).det := by
  sorry

end DiazModulus

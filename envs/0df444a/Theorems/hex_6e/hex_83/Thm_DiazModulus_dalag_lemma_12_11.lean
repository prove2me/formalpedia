-- Prove2me | Theorems.hex_6e.hex_83.Thm_DiazModulus_dalag_lemma_12_11
-- name    : DiazModulus.dalag_lemma_12_11
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-30T06:46:52.672408+00:00
-- url     : https://prove2.me/theorems/6e838aff-366c-573c-aa9d-b2413f7ee160
-- title:
--   Waldschmidt 2000 (DALAG), Lemma 12.11: a matrix of bilinear forms in X and Y is a product AB, A with linear forms in X, B with linear forms in Y
-- statement:
--   Let $k$ be a commutative ring, let $d, \ell, S, T \ge 0$, and let $M$ be the $d \times \ell$ matrix with entries in $k[X_0, \dots, X_S, Y_0, \dots, Y_T]$ given by
--   $$M_{ij} = \sum_{s=0}^{S} \sum_{t=0}^{T} m_{ijst}\, X_s Y_t, \qquad m_{ijst} \in k.$$
--   Then there are $c \ge 0$, a $d \times c$ matrix $A$ whose entries are linear forms in $X_0, \dots, X_S$ with coefficients in $k$, and a $c \times \ell$ matrix $B$ whose entries are linear forms in $Y_0, \dots, Y_T$ with coefficients in $k$, such that $M = AB$.
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, Lemma 12.11 (p. 428), over any commutative ring k (the book works over a field; the proof uses no division), with the inner size of the product left existential. As printed, A = (X₀I_d, …, X_S I_d) and B is the column of the d × ℓ blocks (Σₜ m_ijst Yₜ)ᵢⱼ, s = 0, …, S; there are S + 1 blocks, so A is d × (S + 1)d, where the printed text says d × dS. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_lemma_12_11 {k : Type*} [CommRing k] {d l S T : ℕ}
    (m : Fin d → Fin l → Fin (S + 1) → Fin (T + 1) → k) :
    ∃ (c : ℕ) (A : Matrix (Fin d) (Fin c) (MvPolynomial (Fin (S + 1) ⊕ Fin (T + 1)) k))
      (B : Matrix (Fin c) (Fin l) (MvPolynomial (Fin (S + 1) ⊕ Fin (T + 1)) k)),
      (∀ i a, ∃ f : Fin (S + 1) → k, A i a = ∑ s, MvPolynomial.C (f s) * MvPolynomial.X (Sum.inl s)) ∧
      (∀ a j, ∃ g : Fin (T + 1) → k, B a j = ∑ t, MvPolynomial.C (g t) * MvPolynomial.X (Sum.inr t)) ∧
      A * B = Matrix.of fun i j => ∑ s, ∑ t,
        MvPolynomial.C (m i j s t) * MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr t) := by
  sorry

end DiazModulus

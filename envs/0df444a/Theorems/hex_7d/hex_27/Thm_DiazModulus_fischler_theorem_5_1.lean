-- Prove2me | Theorems.hex_7d.hex_27.Thm_DiazModulus_fischler_theorem_5_1
-- name    : DiazModulus.fischler_theorem_5_1
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-29T15:20:26.691133+00:00
-- url     : https://prove2.me/theorems/7d27ec85-f298-5d27-80ca-a7c2a7805894
-- title:
--   Fischler 2001, Th. 5.1 (Veronese cone), for (k, m) ≠ (2, 2), with a vector hyperplane: if m, k ≥ 2 and (Σᵢ λᵢXᵢ)ᵏ has its coefficients in ℒ̃, it lies in a vector hyperplane defined over Q̄
-- statement:
--   Here $\overline{\mathbb Q}$ is the field of algebraic numbers, $\mathcal L$ the set of logarithms of algebraic numbers ($z \in \mathbb C$ with $e^z$ algebraic), and $\widetilde{\mathcal L}$ the $\overline{\mathbb Q}$-vector space spanned by $1$ and $\mathcal L$. A subspace $S \subseteq \mathbb C^d$ is *rational* if it is spanned by vectors with algebraic coordinates.
--
--   Let $m \ge 2$ and $k \ge 2$ with $(k, m) \neq (2, 2)$, let $\lambda_1, \dots, \lambda_m \in \mathbb C$, and put
--   $$P = (\lambda_1 X_1 + \dots + \lambda_m X_m)^k \in \mathbb C[X_1, \dots, X_m].$$
--   Write $P_s$ for the coefficient of the monomial $X^s = X_1^{s_1} \cdots X_m^{s_m}$ in $P$, and suppose that $P_s \in \widetilde{\mathcal L}$ for every $s$. Then there is a non-zero polynomial $\Psi \in \mathbb C[X_1, \dots, X_m]$, homogeneous of degree $k$, whose coefficients $\Psi_s$ are algebraic, such that
--   $$\sum_{|s| = k} \Psi_s P_s = 0.$$
--   Read the homogeneous polynomials of degree $k$ in $m$ variables as $\operatorname{Sym}^k(\mathbb C^m)$, with the monomials $X^s$ as a basis defined over $\overline{\mathbb Q}$. Then $P$ is the point $v \cdots v$ ($k$ factors, $v = (\lambda_1, \dots, \lambda_m)$) of the affine cone $\mathcal V(k, m)$ over the Veronese variety, and the conclusion says that it lies in the vector hyperplane $\sum_s \Psi_s x_s = 0$ of $\operatorname{Sym}^k(\mathbb C^m)$, which is defined over $\overline{\mathbb Q}$: Fischler's Conjecture 2 for $\mathcal V(k, m)$, with a hyperplane through $0$.
-- source:
--   S. Fischler, Orbits under algebraic groups and logarithms of algebraic numbers, Acta Arith. 100 (2001), 167–187, Th. 5.1 (p. 179), in the setting of §5.1 (m ≥ 2, k ≥ 2, p. 178), with Conjecture 2 (p. 168) for the affine cone 𝒱(k, m) over the Veronese variety, in the coordinates of the basis e_I of Symᵏ(ℂᵐ), which is defined over Q̄ (p. 170), Symᵏ(ℂᵐ) being read as the space of homogeneous polynomials of degree k in m variables (p. 184). Printed under (k, m) ≠ (2, 2) and (k, m) ≠ (3, 2), through the orbit results of §4 (the remark after Th. 4.5); the exclusion of (3, 2) comes from the suitability condition (p. 172) on which §4 rests. Fischler indicates (p. 179) that §6 gives a more precise result as soon as (k, m) ≠ (2, 2) (Th. 6.2). The theorem follows from §6 as Fischler indicates, and is proved here that way, under the weaker hypothesis (k, m) ≠ (2, 2). The conclusion is slightly stronger than printed: the hyperplane is a vector hyperplane, where Conjecture 2 asks for an affine one; Fischler notes that his method gives vector hyperplanes (p. 169). Fischler's ℒ, the Q̄-vector space spanned by 1 and the logarithms of algebraic numbers, is ℒ̃ here. The proof uses the bound n ≤ 2, and n ≤ 1 for k ≥ 3, on the dimension n of the Q̄-span of λ₁, …, λₘ, from the proof of Th. 6.2 (pp. 184–185): it gives n < m, so Σ gᵢλᵢ = 0 for algebraic gᵢ not all zero; the derivation Σ gᵢ ∂/∂Xᵢ kills P, and one coefficient of the result gives Ψ. Proved from DiazModulus.fischler_linear_pow_prod_mem and DiazModulus.fischler_power_span_finrank. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem fischler_theorem_5_1 {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hkm : (k, m) ≠ (2, 2))
    (P : MvPolynomial (Fin m) ℂ) (hP : ∀ s, P.coeff s ∈ LogAlgTilde) (Λ : Fin m → ℂ)
    (hPΛ : P = (∑ i, MvPolynomial.C (Λ i) * MvPolynomial.X i) ^ k) :
    ∃ Ψ : MvPolynomial (Fin m) ℂ, (∀ s, Ψ.coeff s ∈ Qbar) ∧ Ψ ≠ 0 ∧ Ψ.IsHomogeneous k ∧
      ∑ s ∈ Ψ.support, Ψ.coeff s * P.coeff s = 0 := by
  sorry

end DiazModulus

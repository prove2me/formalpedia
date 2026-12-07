-- Prove2me | Theorems.hex_a2.hex_d1.Thm_HaagDuality2D_theorem_3_7_1
-- name    : HaagDuality2D.theorem_3_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:30.03492+00:00
-- url     : https://prove2.me/theorems/a2d1a765-c6b5-54e9-8fd7-062be3e1678b
-- title:
--   Theorem 3.7.1 — local topological quantum order for biconnected $A$
-- statement:
--   Let $A$ be a biconnected C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$. Let $\Lambda$ be a finite rectangular region and $\Sigma\subset\Lambda$ a rectangular subregion with $\partial\Sigma\subseteq\Lambda^\circ$. Then there is a positive linear functional $c_\Sigma:\operatorname{End}H_\Sigma\to\mathbb C$ with
--   $$(\Gamma_\Lambda)^\dagger\circ X_\Sigma\circ\Gamma_\Lambda=c_\Sigma(X_\Sigma)\cdot\rho_{\partial\Lambda}\qquad(95)$$
--   for all $X_\Sigma\in\operatorname{End}H_\Sigma$. Moreover, for a linear functional $c_\Sigma$, (95) for all $X_\Sigma$ is equivalent to
--   $$Q_\Lambda\circ X_\Sigma\circ Q_\Lambda=c_\Sigma(X_\Sigma)\cdot Q_\Lambda\qquad(96)$$
--   for all $X_\Sigma$; this is the local topological quantum order condition.
--
--   LTQO is what makes the frustration-free state of the infinite system unique.
--
--   Differences from the source:
--   - encoding: $\Sigma\subset\Lambda$ → $\Sigma\subseteq\Lambda$; reason: $\Sigma=\Lambda$ is excluded anyway by $\partial\Sigma\subseteq\Lambda^\circ$ ($\partial\Lambda$ is non-empty and disjoint from $\Lambda^\circ$)
--   - encoding: $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ with any valid $\tilde\kappa_{\partial\Lambda}$ (Eq. (86)) → $Q_\Lambda$ built with a fixed valid choice `kappaChoice Λ`; reason: the paper allows any valid choice; existence of one is Remark 3.4.7
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 35, Theorem 3.7.1

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Theorem 3.7.1 (local topological quantum order): for a biconnected `A`, a finite rectangle
`Λ` and a rectangle `Σ ⊂ Λ` with `∂Σ ⊆ Λ°`, there is a positive linear functional `c_Σ` on
`End H_Σ` with `Γ_Λ† X_Σ Γ_Λ = c_Σ(X_Σ) ρ_{∂Λ}` (Eq. (95)) for all `X_Σ`; and for a linear
functional `c_Σ`, Eq. (95) for all `X_Σ` is equivalent to `Q_Λ X_Σ Q_Λ = c_Σ(X_Σ) Q_Λ`
(Eq. (96)) for all `X_Σ`. -/
theorem theorem_3_7_1 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (hbic : P.IsBiconnected) (Λ S : Finset Site)
    (hΛ : IsRectangle Λ) (hS : IsRectangle S) (hSΛ : S ⊆ Λ) (hbd : bdry S ⊆ interior Λ) :
    (∃ c : LocalAlg (Dir → Fin n) S →ₗ[ℂ] ℂ, (∀ X, 0 ≤ c (Xᴴ * X)) ∧
      ∀ X, (P.GammaReg Φ Λ)ᴴ * ext Λ X * P.GammaReg Φ Λ = c X • P.rho Φ Λ) ∧
    ∀ c : LocalAlg (Dir → Fin n) S →ₗ[ℂ] ℂ,
      (∀ X, (P.GammaReg Φ Λ)ᴴ * ext Λ X * P.GammaReg Φ Λ = c X • P.rho Φ Λ) ↔
        (∀ X, P.QTN Φ Λ * ext Λ X * P.QTN Φ Λ = c X • P.QTN Φ Λ) := by sorry

end HaagDuality2D

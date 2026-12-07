-- Prove2me | Theorems.hex_d1.hex_bd.Thm_HaagDuality2D_lemma_3_6_2
-- name    : HaagDuality2D.lemma_3_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:41.462734+00:00
-- url     : https://prove2.me/theorems/d1bd6f31-4381-5ca5-91ae-414620bb1825
-- title:
--   Lemma 3.6.2 — $\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\rho_{\partial\Lambda}=\Gamma_\Lambda$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$ and $\Lambda\subset\mathbb Z^2$ a comb-like region. For every valid boundary weight $\tilde\kappa_{\partial\Lambda}$,
--   $$\Gamma_\Lambda\circ\tilde\kappa_{\partial\Lambda}^{-2}\circ\rho_{\partial\Lambda}=\Gamma_\Lambda.$$
--
--   Consequently $\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ is a projection fixing the image of $\Gamma_\Lambda$.
--
--   Differences from the source:
--   - reading: $\tilde\kappa_{\partial\Lambda}$ 'any automorphism as in Remark 3.4.7' → $\tilde\kappa_{\partial\Lambda}=\bigotimes_{e}\tilde\kappa_e$ with each $\tilde\kappa_e$ positive definite such that the network of the $\Phi_{\partial x}(\Omega)$ with $\tilde\kappa_e$ on $\partial\Lambda$ and the weights (77) on $\Lambda^\circ$ equals $\Gamma_\Lambda$ (`IsValidKappa`); reason: this is the replacement of $\bigotimes_x\kappa_{\partial x}$ described in Eqs. (75)–(77)
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 29, Lemma 3.6.2

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Lemma 3.6.2: for a comb-like region `Λ`, `Γ_Λ ∘ κ̃_{∂Λ}^{-2} ∘ ρ_{∂Λ} = Γ_Λ` (for every valid
`κ̃_{∂Λ}`). -/
theorem lemma_3_6_2 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (Λ : Finset Site) (hΛ : IsCombLike (Λ : Set Site))
    (κt : Edge → Matrix (Fin n) (Fin n) ℂ) (hκ : P.IsValidKappa Φ Λ κt) :
    P.GammaReg Φ Λ * ((CWHAPair.kappaOp Λ κt)⁻¹) ^ 2 * P.rho Φ Λ = P.GammaReg Φ Λ := by sorry

end HaagDuality2D

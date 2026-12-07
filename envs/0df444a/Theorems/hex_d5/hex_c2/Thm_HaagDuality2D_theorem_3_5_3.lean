-- Prove2me | Theorems.hex_d5.hex_c2.Thm_HaagDuality2D_theorem_3_5_3
-- name    : HaagDuality2D.theorem_3_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:44.357493+00:00
-- url     : https://prove2.me/theorems/d5c28c4d-0964-5c16-a620-51428e33dc5e
-- title:
--   Theorem 3.5.3 — bulk-boundary correspondence $\rho_{\partial\Lambda}=\tilde\kappa_{\partial\Lambda}\Phi_{\partial\Lambda}(\Omega)\tilde\kappa_{\partial\Lambda}$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$ and $\Lambda\subset\mathbb Z^2$ a comb-like region. Then for every valid boundary weight $\tilde\kappa_{\partial\Lambda}$ (Remark 3.4.7) the transfer operator $\rho_{\partial\Lambda}=\Gamma_\Lambda^\dagger\Gamma_\Lambda$ satisfies
--   $$\rho_{\partial\Lambda}=\tilde\kappa_{\partial\Lambda}\circ\Phi_{\partial\Lambda}(\Omega)\circ\tilde\kappa_{\partial\Lambda},$$
--   where $\Phi_{\partial\Lambda}=(\bigotimes_{\partial^\leftarrow\Lambda}\bar\Phi\otimes\bigotimes_{\partial^\to\Lambda}\Phi)\circ\Delta^{(|\partial\Lambda|-1)}$ takes the coproduct factors in anticlockwise order along $\partial\Lambda$.
--
--   The bulk of the network collapses onto a matrix product operator on its boundary.
--
--   Differences from the source:
--   - reading: $\tilde\kappa_{\partial\Lambda}$ 'any automorphism as in Remark 3.4.7' → $\tilde\kappa_{\partial\Lambda}=\bigotimes_{e}\tilde\kappa_e$ with each $\tilde\kappa_e$ positive definite such that the network of the $\Phi_{\partial x}(\Omega)$ with $\tilde\kappa_e$ on $\partial\Lambda$ and the weights (77) on $\Lambda^\circ$ equals $\Gamma_\Lambda$ (`IsValidKappa`); reason: this is the replacement of $\bigotimes_x\kappa_{\partial x}$ described in Eqs. (75)–(77)
--   - encoding: coproduct factors of $\Phi_{\partial\Lambda}$ in anticlockwise order along $\partial\Lambda$, origin irrelevant → a chosen anticlockwise enumeration `traversal Λ` of $\partial\Lambda$; reason: the starting edge does not matter for the cocentral $\Omega$ (Section 3.5); existence of the enumeration is Remark 3.4.5
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 25, Theorem 3.5.3

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Theorem 3.5.3 (bulk-boundary correspondence): for a comb-like region `Λ`,
`ρ_{∂Λ} = κ̃_{∂Λ} ∘ Φ_{∂Λ}(Ω) ∘ κ̃_{∂Λ}` for every valid `κ̃_{∂Λ}` (Remark 3.4.7). -/
theorem theorem_3_5_3 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (Λ : Finset Site) (hΛ : IsCombLike (Λ : Set Site))
    (κt : Edge → Matrix (Fin n) (Fin n) ℂ) (hκ : P.IsValidKappa Φ Λ κt) :
    P.rho Φ Λ = CWHAPair.kappaOp Λ κt * P.PhiBdry Φ Λ P.Omega * CWHAPair.kappaOp Λ κt := by sorry

end HaagDuality2D

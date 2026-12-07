-- Prove2me | Theorems.hex_50.hex_17.Thm_HaagDuality2D_claim_3_7_2
-- name    : HaagDuality2D.claim_3_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:00.627324+00:00
-- url     : https://prove2.me/theorems/50174bfc-5d66-5ba9-bb62-8d6e788d13fa
-- title:
--   Claim 3.7.2 — exchanging black and white tensors of $\Phi_{\partial R}(\Omega)$ by reversing the virtual order
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$, $R\subset\mathbb Z^2$ a comb-like region and $e_1,\dots,e_m$ the anticlockwise order of $\partial R$ used in
--   $$\Phi_{\partial R}(\Omega)=\Big(\bigotimes_{\partial^\leftarrow R}\bar\Phi\otimes\bigotimes_{\partial^\to R}\Phi\Big)(\Omega_{(1)}\otimes\Omega_{(2)}\otimes\cdots\otimes\Omega_{(m)}).$$
--   Then also
--   $$\Phi_{\partial R}(\Omega)=\Big(\bigotimes_{\partial^\leftarrow R}\Phi^t\otimes\bigotimes_{\partial^\to R}\bar\Phi^t\Big)(\Omega_{(1)}\otimes\Omega_{(m)}\otimes\cdots\otimes\Omega_{(2)}),$$
--   that is, the black and white tensors of the matrix product operator can be exchanged simultaneously by reversing the order of composition at the virtual level.
--
--   This is used to bring the observable side of the LTQO computation to a single irreducible sector.
--
--   Differences from the source:
--   - encoding: $\Phi^t$ on $H^*$ and $\bar\Phi^t$ on $H^{**}\cong H$ → matrix entries $\Phi^t(y)_{ab}=\Phi(y)_{ba}$ and $\bar\Phi^t(y)_{ab}=\Phi(J y)_{ab}$; reason: transposes are transposed matrices in the dual bases
--   - encoding: coproduct factors of $\Phi_{\partial\Lambda}$ in anticlockwise order along $\partial\Lambda$, origin irrelevant → a chosen anticlockwise enumeration `traversal Λ` of $\partial\Lambda$; reason: the starting edge does not matter for the cocentral $\Omega$ (Section 3.5); existence of the enumeration is Remark 3.4.5
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 37, Claim 3.7.2 (in the proof of Theorem 3.7.1)

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Claim 3.7.2 (proof of Theorem 3.7.1): for a comb-like `R`, with `e₁, …, e_m` the
anticlockwise order of `∂R` used in `Φ_{∂R}`,
`Φ_{∂R}(Ω) = (⊗_{∂←R} Φ^t ⊗ ⊗_{∂→R} Φ̄^t)(Ω₍₁₎ ⊗ Ω₍ₘ₎ ⊗ ⋯ ⊗ Ω₍₂₎)`: entrywise, the leg
functionals `Φ^t(·)_{ab} = Φ(·)_{ba}` (on `∂←R`) and `Φ̄^t(·)_{ab} = Φ(J ·)_{ab}` (on `∂→R`) are
paired with the coproduct factors in the order `e₁, e_m, e_{m-1}, …, e₂`. -/
theorem claim_3_7_2 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (R : Finset Site) (hR : IsCombLike (R : Set Site)) :
    P.PhiBdry Φ R P.Omega = fun β β' =>
      P.convList
        (match (traversal R).filterMap (fun e =>
            if h : e ∈ bdry R then
              some (if e ∈ bdryOut R then CWHAPair.entryPhi Φ (β' ⟨e, h⟩) (β ⟨e, h⟩)
                else P.entryPhibar Φ (β' ⟨e, h⟩) (β ⟨e, h⟩))
            else none) with
          | [] => []
          | f :: fs => f :: fs.reverse)
        P.Omega := by sorry

end HaagDuality2D

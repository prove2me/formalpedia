-- Prove2me | Theorems.hex_a9.hex_c8.Thm_HaagDuality2D_theorem_3_6_1
-- name    : HaagDuality2D.theorem_3_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:14.335849+00:00
-- url     : https://prove2.me/theorems/a9c8a98d-9d12-534a-96b0-dc81bf230c91
-- title:
--   Theorem 3.6.1 — commuting frustration-free parent Hamiltonian with $\ker H_\Lambda=\operatorname{Im}\Gamma_\Lambda$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$ and let $\Theta$ be the finite-range interaction $\Theta(\Sigma)=Q_\Sigma^\perp=\mathrm{Id}-Q_\Sigma$ if $\Sigma$ is a plaquette and $0$ otherwise. For every finite $\Lambda$ the local Hamiltonian
--   $$H_\Lambda:=\sum_{\Sigma\subseteq\Lambda}\Theta(\Sigma)=\sum_{P\subseteq\Lambda}Q_P^\perp$$
--   (sum over the plaquettes contained in $\Lambda$). If $\Lambda$ is comb-like and a union of plaquettes, then $H_\Lambda$ is a commuting parent Hamiltonian of the tensor network states: it is self-adjoint and positive, $\ker H_\Lambda=G_\Lambda:=\operatorname{Im}\Gamma_\Lambda$, it is frustration free ($Q_P^\perp\circ\Gamma_\Lambda=0$ for every plaquette $P\subseteq\Lambda$), and its local terms commute pairwise ($Q_P^\perp Q_Q^\perp=Q_Q^\perp Q_P^\perp$).
--
--   $\Theta$ is the interaction whose unique frustration-free state is studied in Section 4.
--
--   Differences from the source:
--   - reading: '$H_\Lambda$ is a minimal local commuting parent Hamiltonian', explained by 'That is, …' → the properties listed after 'That is'; reason: the theorem itself spells the phrase out as these properties
--   - encoding: $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ with any valid $\tilde\kappa_{\partial\Lambda}$ (Eq. (86)) → $Q_\Lambda$ built with a fixed valid choice `kappaChoice Λ`; reason: the paper allows any valid choice; existence of one is Remark 3.4.7
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 28, Theorem 3.6.1

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Theorem 3.6.1. For the interaction `Θ(Σ) = Id - Q_Σ` (plaquettes) the local Hamiltonian
`H_Λ = Σ_{Σ ⊆ Λ} Θ(Σ)` equals `Σ_{P ⊆ Λ} Q_P^⊥`; if `Λ` is comb-like and a union of plaquettes,
`H_Λ` is self-adjoint and positive, `ker H_Λ = Im Γ_Λ`, it is frustration free
(`Q_P^⊥ ∘ Γ_Λ = 0` for every plaquette `P ⊆ Λ`) and its local terms commute pairwise. -/
theorem theorem_3_6_1 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) :
    (∀ Λ : Finset Site,
      (P.Theta Φ).ham Λ = ∑ z ∈ plaqAnchors Λ, ext Λ (1 - P.QTN Φ (plaq z))) ∧
    ∀ Λ : Finset Site, IsCombLike (Λ : Set Site) → IsUnionOfPlaquettes Λ →
      ((P.Theta Φ).ham Λ).IsHermitian ∧ ((P.Theta Φ).ham Λ).PosSemidef ∧
      LinearMap.ker (Matrix.toLin' ((P.Theta Φ).ham Λ)) =
        LinearMap.range (Matrix.toLin' (P.GammaReg Φ Λ)) ∧
      (∀ z ∈ plaqAnchors Λ, (1 - ext Λ (P.QTN Φ (plaq z))) * P.GammaReg Φ Λ = 0) ∧
      (∀ z ∈ plaqAnchors Λ, ∀ z' ∈ plaqAnchors Λ,
        (1 - ext Λ (P.QTN Φ (plaq z))) * (1 - ext Λ (P.QTN Φ (plaq z'))) =
          (1 - ext Λ (P.QTN Φ (plaq z'))) * (1 - ext Λ (P.QTN Φ (plaq z)))) := by sorry

end HaagDuality2D

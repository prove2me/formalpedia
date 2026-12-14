-- Prove2me | Theorems.hex_c7.hex_e7.Thm_HaagDuality2D_corollary_3_7_3
-- name    : HaagDuality2D.corollary_3_7_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:03.074615+00:00
-- url     : https://prove2.me/theorems/c7e71e6c-9765-5211-a3a6-02294c80166c
-- title:
--   Corollary 3.7.3 — the frustration-free state $\omega_0$ exists, is unique, pure, and the limit of every boundary condition
-- statement:
--   Let $A$ be a biconnected C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$. For a finite rectangle $\Lambda$ and $X\in H_{\partial\Lambda}$ let $\omega_{\Lambda,X}(O)=\langle\Gamma_\Lambda(X),O\,\Gamma_\Lambda(X)\rangle$ on $\operatorname{End}H_\Lambda$. Then there is a unique frustration-free state $\omega_0$ of the quasi-local algebra for the interaction $\Theta$ of Theorem 3.6.1 ($\omega_0(\Theta(X))=0$ for all finite $X$); it is pure; and
--   $$\omega_0(O)=\lim_{k\to\infty}\omega_{\Lambda_k,X_k}(O)$$
--   for every local observable $O$ and every increasing and absorbing sequence $k\mapsto(\Lambda_k,X_k)$ of rectangles $\Lambda_k$ and boundary conditions $X_k\in H_{\partial\Lambda_k}$ such that each $\omega_{\Lambda_k,X_k}$ is a state.
--
--   $\omega_0$ is the state for which Haag duality is proved.
--
--   Differences from the source:
--   - encoding: '$\omega_{\Lambda,X}$ is a state, i.e. a positive unital linear functional' → $\omega_{\Lambda,X}(1)=1$; reason: $\omega_{\Lambda,X}(O^*O)=\|O\Gamma_\Lambda X\|^2\ge0$ always
--   - encoding: $\omega_{\Lambda_k,X_k}(O)$ for a local $O$ → $\omega_{\Lambda_k,X_k}(O\otimes1)$, and $0$ for the finitely many $k$ with $O$ not yet supported in $\Lambda_k$; reason: only the limit enters
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - encoding: $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ with any valid $\tilde\kappa_{\partial\Lambda}$ (Eq. (86)) → $Q_\Lambda$ built with a fixed valid choice `kappaChoice Λ`; reason: the paper allows any valid choice; existence of one is Remark 3.4.7
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 38, Corollary 3.7.3

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Corollary 3.7.3: for a biconnected `A` there is a unique frustration-free state `ω₀` of the
interaction `Θ`; it is pure, and `ω₀(O) = lim_k ω_{Λ_k, X_k}(O)` for every local `O` and every
increasing absorbing sequence of rectangles `Λ_k` with boundary conditions `X_k` for which
`ω_{Λ_k, X_k}(O) = ⟨Γ_{Λ_k}(X_k), O Γ_{Λ_k}(X_k)⟩` is a state. -/
theorem corollary_3_7_3 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (hbic : P.IsBiconnected) :
    ∃ ω₀ : QLState (Dir → Fin n),
      ω₀.IsFrustrationFree (P.Theta Φ) ∧ ω₀.IsPure ∧
      (∀ ω : QLState (Dir → Fin n), ω.IsFrustrationFree (P.Theta Φ) → ω.val = ω₀.val) ∧
      ∀ (Λs : ℕ → Finset Site) (Xs : (k : ℕ) → EuclideanSpace ℂ (bdry (Λs k) → Fin n)),
        (∀ k, IsRectangle (Λs k)) → Monotone Λs → (∀ S : Finset Site, ∃ k, S ⊆ Λs k) →
        (∀ k, P.omegaLX Φ (Λs k) (Xs k) 1 = 1) →
        ∀ (S : Finset Site) (O : LocalAlg (Dir → Fin n) S),
          Tendsto (fun k => P.omegaLX Φ (Λs k) (Xs k) (ext (Λs k) O)) atTop (𝓝 (ω₀.val S O)) := by sorry

end HaagDuality2D

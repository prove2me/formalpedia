-- Prove2me | Theorems.hex_ba.hex_be.Thm_HaagDuality2D_proposition_3_4_8
-- name    : HaagDuality2D.proposition_3_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:49.531796+00:00
-- url     : https://prove2.me/theorems/babe2419-9417-5cdf-bd2c-1110eca7ff09
-- title:
--   Proposition 3.4.8 — the boundary of a comb-like $\Sigma$ can carry the weight $b(\omega)^{1/2}$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$, $L$ a finite rectangular region and $\Sigma\subseteq L$ a comb-like region with $\partial\Sigma\subseteq L^\circ$. Then $\tilde\kappa_e:=b(\omega)^{1/2}$ for all $e\in\partial\Sigma$ is a valid choice for $\Gamma_L$: there are positive definite operators $w_e$ on the edges $e\in\partial L\cup L^\circ$ with $w_e=b(\omega)^{1/2}$ for every $e\in\partial\Sigma$ such that the network of the tensors $\Phi_{\partial x}(\Omega)$, $x\in L$, with the weights $w_e$ equals $\Gamma_L$.
--
--   This lets $\Gamma_L$ be cut along $\partial\Sigma$ with the bare weight $b(\omega)^{1/2}$, which is used to compare inside and outside of a region.
--
--   Differences from the source:
--   - reading: '$\tilde\kappa_e:=b(\omega)^{1/2}$ for all $e\in\partial\Sigma$ is a valid choice for $\Gamma_L$ as in Remark 3.4.7' → existence of positive definite weights on all edges of $L$, equal to $b(\omega)^{1/2}$ on $\partial\Sigma$, whose network of the $\Phi_{\partial x}(\Omega)$ is $\Gamma_L$; reason: validity in Remark 3.4.7 means that the redistributed weights reproduce $\Gamma_L$; the proof moves the plaquette weights onto $\partial\Sigma$ and keeps edge weights elsewhere
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 24, Proposition 3.4.8

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Proposition 3.4.8: if `Σ` is a comb-like subregion of a finite rectangle `L` with
`∂Σ ⊆ L°`, then `Γ_L` is the network of the tensors `Φ_{∂x}(Ω)` for an assignment of positive
invertible weights to the edges of `L` that is `b(ω)^{1/2}` on every edge of `∂Σ`. -/
theorem proposition_3_4_8 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (L S : Finset Site) (hL : IsRectangle L)
    (hS : IsCombLike (S : Set Site)) (hSL : S ⊆ L) (hbd : bdry S ⊆ interior L) :
    ∃ w : Edge → Matrix (Fin n) (Fin n) ℂ,
      (∀ e ∈ bdry L ∪ interior L, (w e).PosDef) ∧
      (∀ e ∈ bdry S, w e = (P.bomega Φ) ^ ((1 / 2 : ℝ))) ∧
      CWHAPair.net L (fun _ => P.PhiSite Φ P.Omega) w = P.GammaReg Φ L := by sorry

end HaagDuality2D

-- Prove2me | Theorems.hex_4b.hex_60.Thm_HaagDuality2D_corollary_4_1_5
-- name    : HaagDuality2D.corollary_4_1_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:31.787854+00:00
-- url     : https://prove2.me/theorems/4b60293a-9d73-537b-8dfe-ea9ee69f403a
-- title:
--   Corollary 4.1.5 — approximate Haag duality for biconnected C*-weak Hopf tensor network states
-- statement:
--   Let $A$ be a biconnected C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$, $\omega_0$ the frustration-free state of the two-dimensional tensor network model and $(\mathcal H,\pi,\Omega)$ its GNS triple. Then $\omega_0$ satisfies approximate Haag duality: for every $\varphi\in(0,2\pi)$ and $\varepsilon>0$ with $\varphi+4\varepsilon<2\pi$ there are $R_{\varphi,\varepsilon}>0$ and non-increasing functions $f_{\varphi,\varepsilon,\delta}$ on $[0,\infty)$ with limit $0$ such that for every cone $\Lambda$ of opening angle $\varphi$ there is a unitary $U_{\Lambda,\varepsilon}$ with
--   $$\pi(\mathcal A_{\Lambda^c})'\subset\operatorname{Ad}(U_{\Lambda,\varepsilon})\big(\pi(\mathcal A_{(\Lambda-R_{\varphi,\varepsilon}e_\Lambda)_\varepsilon})''\big),$$
--   and for all $\delta>0$, $t\ge0$ a unitary $\tilde U_{\Lambda,\varepsilon,\delta,t}\in\pi(\mathcal A_{\Lambda_{\varepsilon+\delta}-te_\Lambda})''$ with $\|U_{\Lambda,\varepsilon}-\tilde U_{\Lambda,\varepsilon,\delta,t}\|\le f_{\varphi,\varepsilon,\delta}(t)$.
--
--   This is the paper's Main result 1; approximate Haag duality is the input for the construction of braided C\*-tensor categories of anyons.
--
--   Differences from the source:
--   - reading: 'decreasing functions $f_{\varphi,\varepsilon,\delta}$' → non-increasing functions; reason: the paper's proof uses $f=0$, which is non-increasing but not strictly decreasing
--   - encoding: cones $\Lambda$ with $|\arg\Lambda|=\varphi$ → the cones $\Lambda_{a,\theta,\varphi/2}$, $a\in\mathbb R^2$, $\theta\in\mathbb R$; reason: $|\arg\Lambda_{a,\theta,\varphi'}|=2\varphi'$
--   - encoding: $\omega_0$, the unique frustration-free state of Corollary 3.7.3 → any state $\omega$ that is frustration free for $\Theta$; reason: by Corollary 3.7.3 the frustration-free state exists and is unique, so $\omega=\omega_0$; existence and uniqueness are the milestone Corollary 3.7.3, not hypotheses
--   - encoding: the GNS triple of $\omega_0$ → any GNS triple $(\mathcal H,\pi,\Omega)$ of $\omega$; reason: the GNS triple is unique up to unitary equivalence and the conclusion is invariant under it
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 42, Corollary 4.1.5

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Corollary 4.1.5: the GNS representation of the frustration-free state `ω₀` of a
two-dimensional biconnected C*-weak Hopf algebra tensor network satisfies approximate Haag
duality. -/
theorem corollary_4_1_5 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (hbic : P.IsBiconnected)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω : QLState (Dir → Fin n)) (hω : ω.IsFrustrationFree (P.Theta Φ))
    (π : QLRep (Dir → Fin n) ℋ) (Ωv : ℋ) (hGNS : IsGNS ω π Ωv) :
    ApproxHaagDuality π := by sorry

end HaagDuality2D

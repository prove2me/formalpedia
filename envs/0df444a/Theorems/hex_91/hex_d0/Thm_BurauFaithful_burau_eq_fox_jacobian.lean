-- Prove2me | Theorems.hex_91.hex_d0.Thm_BurauFaithful_burau_eq_fox_jacobian
-- name    : BurauFaithful.burau_eq_fox_jacobian
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:06:07.701739+00:00
-- url     : https://prove2.me/theorems/91d05972-3e6a-56a7-91e4-f7264c5974ab
-- title:
--   The Burau matrix is the abelianized Fox Jacobian of Artin's right action
-- statement:
--   Let $B_n$ act on the **right** of the free group $F_n=\langle x_1,\dots,x_n\rangle$ by Artin's automorphisms: write $w\cdot\Phi$ for the action, so that $w\cdot(\Phi\Psi)=(w\cdot\Phi)\cdot\Psi$, and $w\cdot\sigma_i$ is given by Artin's formulas $x_i\mapsto x_ix_{i+1}x_i^{-1}$, $x_{i+1}\mapsto x_i$, $x_j\mapsto x_j$ otherwise. In Lean such an action is a homomorphism $R:B_n\to\operatorname{End}(F_n)^{\mathrm{op}}$ with $R(\sigma_i)=$ `artinEndo n i`.
--
--   Let $D_j:F_n\to\mathbb Z[t,t^{-1}]$ be the abelianized Fox derivative with respect to $x_j$, with every generator sent to $t$ (definition `BurauFaithful_FoxCalculus`). Then for every braid $\Phi\in B_n$ the unreduced Burau matrix $\rho_n(\Phi)$ is the Jacobian of this action:
--   $$\rho_n(\Phi)_{ab}=D_b\bigl(x_a\cdot\Phi\bigr)\qquad(1\le a,b\le n).$$
--
--   For a single generator this is the computation $D(x_ix_{i+1}x_i^{-1})=(1-t,\;t)$, $D(x_i)=(1,\,0)$, which reproduces the block $\begin{pmatrix}1-t&t\\1&0\end{pmatrix}$. The general case follows from the Fox chain rule. This is the algebraic content of the homological description of the Burau representation used in Section 2 of the source. That section defines the Moody polynomial through the lift of the arc $\beta_3^*\Phi$ to the infinite cyclic cover, and that lift is recorded by the Fox derivatives of $x_3\cdot\Phi$. The statement is non-vacuous: such an action $R$ exists (`BurauFaithful.artin_right_action_exists`).
-- source:
--   Bharathram–Birman–Brendle, The Burau representation of B4 is faithful, arXiv:2607.05283v2, Section 2 (pp. 3–5: Burau representation via the action on arcs and the homological Moody polynomial); Birman, Braids, Links and Mapping Class Groups, Ch. 3 (Burau matrices as Fox Jacobians, Thm 3.9 / eq. (3-12)).

import Mathlib
import Definitions.hex_21.hex_d8.Def_BurauFaithful_FoxCalculus
import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo
open BraidsLinksMCG LaurentPolynomial

namespace BurauFaithful

theorem burau_eq_fox_jacobian (n : ℕ)
    (R : ArtinBraidGroup n →* (Monoid.End (FreeGroup (Fin n)))ᵐᵒᵖ)
    (hR : ∀ i : Fin (n - 1), (R (sigma i)).unop = artinEndo n i)
    (Φ : ArtinBraidGroup n) (a b : Fin n) :
    ((burauRep n Φ : GL (Fin n) (LaurentPolynomial ℤ)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) a b =
      foxAb n b ((R Φ).unop (FreeGroup.of a)) := by sorry

end BurauFaithful

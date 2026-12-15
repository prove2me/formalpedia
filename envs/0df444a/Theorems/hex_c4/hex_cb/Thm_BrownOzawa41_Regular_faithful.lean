-- Prove2me | Theorems.hex_c4.hex_cb.Thm_BrownOzawa41_Regular_faithful
-- name    : BrownOzawa41.Regular.faithful
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:32.026259+00:00
-- url     : https://prove2.me/theorems/c4cbaeed-c51a-5031-81cb-71dff15febc8
-- title:
--   The canonical expectation on the reduced crossed product is faithful
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms commuting with scalars and with the star (`StarAction`), and let $\rho : A \to B(H)$ be a unital \*-representation on a Hilbert space $H$. On $K = \ell^2(G, H)$, let $\tilde\rho(a)$ act by $(\tilde\rho(a)\xi)(i) = \rho(i^{-1} \cdot a)\,\xi(i)$ and $\lambda_g$ by $(\lambda_g \xi)(i) = \xi(g^{-1} i)$. The reduced crossed product `Cross ρ G` is the norm closure of the image of the skew group ring $A[G]$ under $\sum_g a_g u_g \mapsto \sum_g \tilde\rho(a_g)\lambda_g$ (`embed`), a C\*-subalgebra of $B(K)$. Assume $\rho$ is injective (faithful). Then `fourier ρ hρ g : Cross ρ G → A` is the continuous linear map with $\rho(\mathrm{fourier}_g(T)) = $ the $(1, g^{-1})$ block of $T$, so that $\mathrm{fourier}_g(\mathrm{embed}(x))$ is the $g$-th coefficient of $x$, and the expectation $E = \mathrm{fourier}_1$ (`expectation`). $u_g$ (`unitaryAt`) is the image of $1 \cdot u_g$. With $A$ ordered as a C\*-algebra: for $T \in A \rtimes_r G$, $E(T^* T) = 0$ if and only if $T = 0$.
--
--   _Role:_ Proposition 4.1.9.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9 (the canonical conditional expectation on a reduced crossed product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)
variable [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa41.Regular.faithful (T : Cross ρ G) :
    (concrete ρ hρ).E (star T * T) = 0 ↔ T = 0 := by sorry

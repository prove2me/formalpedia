-- Prove2me | Theorems.hex_71.hex_97.Thm_APSCounting893_Main_laurent_nonpole_monomial_residue_zero
-- name    : APSCounting893.Main.laurent_nonpole_monomial_residue_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:13.338955+00:00
-- url     : https://prove2.me/theorems/719783d7-ce70-54c2-b632-4c7f52ec3350
-- title:
--   Non-pole monomials have zero Jacobian-weighted residue
-- statement:
--   Let $R$ be a commutative $\mathbb Q$-algebra, let $U_1,\ldots,U_n$ be units in the finite Laurent polynomial ring $R[X_1^{\pm1},\ldots,X_n^{\pm1}]$, and let $m_1,\ldots,m_n\in\mathbb Z$. If at least one exponent differs from $-1$, then
--   $$\operatorname{Res}_X\left(\prod_{i=1}^n U_i^{m_i}\right)
--   \det\left(\frac{\partial U_i}{\partial X_j}\right)_{i,j}=0.$$
--   Residue extracts the coefficient of $X_1^{-1}\cdots X_n^{-1}$. The coefficient ring may contain nilpotents. Unit powers are genuine integer powers, including negative exponents.
--
--   This is the vanishing part of formal residue change of variables. It isolates the all-minus-one monomial as the only remaining contribution.
-- source:
--   Guoce Xin, A residue theorem for Malcev–Neumann series, Advances in Applied Mathematics 35 (2005), 271–293; arXiv:math/0409190, Lemma 3.13, pp. 11–12, https://arxiv.org/pdf/math/0409190. Finite Laurent-polynomial specialization over a commutative rational algebra, using the same primitive and Jacobian product-rule argument. This supports the algebraic residue proof of Andrews–Garg–Schost arXiv:2602.17904 Lemma 5.9, invoked by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.laurent_nonpole_monomial_residue_zero {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ) (m : Fin n → ℤ)
    (hNonpole : ∃ i,m i≠-1) :
    laurentResidue ((∏ i : Fin n,(↑(u i^(m i)) : MultivariateLaurent n R))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=0 := by sorry

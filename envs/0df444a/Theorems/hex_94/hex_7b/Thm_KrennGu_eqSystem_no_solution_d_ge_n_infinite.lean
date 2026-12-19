-- Prove2me | Theorems.hex_94.hex_7b.Thm_KrennGu_eqSystem_no_solution_d_ge_n_infinite
-- name    : KrennGu.eqSystem_no_solution_d_ge_n_infinite
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:31:05.172117+00:00
-- url     : https://prove2.me/theorems/947b83fc-a058-5374-9555-f35005c2f791
-- title:
--   No Krenn--Gu solutions for $D\ge N$ over an infinite field
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be an infinite field, $N\ge4$ and $D\ge N$. Then no weighting solves the system:
--
--   $$\neg\,\exists W:\ W\text{ solves }\mathcal E(N,D).$$
--
--   Over $\mathbb C$ this range is the result of arXiv:2611.26300; this is a reproof from colour-locking.
-- source:
--   Krenn--Gu formalization notes (November 2026), THEOREM_A_UNIVERSAL_COLOR_LOCKING.md, corollary of Theorem A. Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem

open KrennGu
open scoped BigOperators
set_option autoImplicit false

theorem KrennGu.eqSystem_no_solution_d_ge_n_infinite {F : Type*} [Field F] [Infinite F] {N D : ℕ} (hN : 4 ≤ N) (hD : D ≥ N)
    (W : WeightsN N D F) : ¬ EqSystemN N D W := by sorry

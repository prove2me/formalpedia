-- Prove2me | Theorems.hex_66.hex_b7.Thm_KrennGu_krennGu_4_3_no_bichromatic
-- name    : KrennGu.krennGu_4_3_no_bichromatic
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:29:49.037351+00:00
-- url     : https://prove2.me/theorems/66b7906f-39ff-533e-bdb1-b01e98bd2584
-- title:
--   Solutions with $(N,D)=(4,3)$ have no bichromatic edges
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be a field and let $W$ solve $\mathcal E(4,3)$. Then for all $u\ne v$ and all colours $a\ne b$,
--
--   $$W_{uv}^{ab}=0 .$$
--
--   This concerns the exceptional case $(4,3)$, where solutions do exist.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_D_GE_N_MINUS_1.md, Corollary 3. Equation system as in arXiv:2611.26300.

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

theorem KrennGu.krennGu_4_3_no_bichromatic {F : Type*} [Field F]
    (W : WeightsN 4 3 F) (hW : EqSystemN 4 3 W) :
    ∀ u v : Fin 4, u ≠ v → ∀ a b : Fin 3, a ≠ b → W (mkEdge u v a b) = 0 := by sorry

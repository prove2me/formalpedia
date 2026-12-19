-- Prove2me | Theorems.hex_52.hex_8f.Thm_KrennGu_NoGo64_pureCore_class_21
-- name    : KrennGu.NoGo64.pureCore_class_21
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T21:10:50.866815+00:00
-- url     : https://prove2.me/theorems/528f3888-fe08-5847-8d11-b507f2b1f8bd
-- title:
--   Pure-core class 21 of 32 for $(N,D)=(6,4)$ is impossible
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be a field and take $N=6$, $D=4$. Assign to the vertices the two-element colour sets
--
--   $$S_0=\{0,1\},\ S_1=\{0,1\},\ S_2=\{0,2\},\ S_3=\{0,2\},\ S_4=\{0,3\},\ S_5=\{1,2\}.$$
--
--   There is no solution $W$ of $\mathcal E(6,4)$ together with vertices $v_c(u)$ such that for every vertex $u$ and colour $c\notin S_u$, the vertex $v_c(u)\ne u$ is such that $uv_c(u)$ is pure of colour $c$ (its only nonzero weight is $W^{cc}$), and every other edge at $u$ has zero weight whenever its endpoint colour at $u$ is $c$.
--
--   This is one of 32 representatives, up to permuting vertices and colours, used for the pure-core case of $(6,4)$.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_6_4_NO_GO.md, Case 1, class 21. Equation system as in arXiv:2611.26300.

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
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
import Definitions.hex_d5.hex_29.Def_KrennGu_NoGo64_Bridge

open KrennGu KrennGu.NoGo64
set_option autoImplicit false

theorem KrennGu.NoGo64.pureCore_class_21 {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (mkS 0 0 1 1 2 3 u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    False := by sorry

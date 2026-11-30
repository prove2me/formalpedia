-- Prove2me | Theorems.hex_65.hex_8c.Thm_NCFactorClosure607_Circuits_Aux_poly_basics
-- name    : NCFactorClosure607.Circuits.Aux.poly_basics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:56:40.924803+00:00
-- url     : https://prove2.me/theorems/658c523c-4c0d-5008-8ab8-99bcde387b2d
-- title:
--   Coefficients of reversal, degree, scalars
-- statement:
--   Basic coefficient facts for noncommutative polynomials $P\in F\langle X\rangle$, where $F$ is a field and $X$ a set of noncommuting variables. Write $[w]P$ for the coefficient of the word $w\in X^*$, $\deg P$ for the maximum length of a word with nonzero coefficient (with $\deg 0 = 0$), and $\mathrm{rev}$ (Mathlib's `star`) for the linear map reversing every word.
--
--   1. For every word $w$, $[w]\,\mathrm{rev}(P) = [\overline{w}]\,P$, where $\overline{w}$ is $w$ with its letters in reverse order.
--   2. $\deg \mathrm{rev}(P) = \deg P$.
--   3. If every word with nonzero coefficient in $P$ has length at most $D$, then $\deg P\le D$.
--   4. If $\deg P = 0$, then $P$ is the constant polynomial $[\varepsilon]P$:
--   $$P = [\varepsilon]P\cdot 1 .$$
--
--   These facts are used in the paper's §2 (Reversal) and in the proof of Theorem 1.1: the degree of a reversed cofactor equals the degree of the cofactor, and a cofactor of degree $0$ is a scalar.
-- source:
--   V. Arvind, P. S. Joglekar, Factor Closure in Noncommutative Algebraic Complexity, STOC 2027 submission #607, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/607.pdf, §2 p.4-5 (degree, Reversal)

import Mathlib
import Definitions.hex_89.hex_42.Def_NCFactorClosure607_Circuits_Polynomials

namespace NCFactorClosure607.Circuits.Aux

theorem poly_basics {F : Type*} [Field F] {X : Type*} :
    (∀ (P : FreeAlgebra F X) (w : FreeMonoid X),
        coeff w (star P) = coeff (FreeMonoid.ofList w.toList.reverse) P) ∧
    (∀ P : FreeAlgebra F X, ncDeg (star P) = ncDeg P) ∧
    (∀ (P : FreeAlgebra F X) (D : ℕ), DegLE P D → ncDeg P ≤ D) ∧
    (∀ P : FreeAlgebra F X, ncDeg P = 0 → P = algebraMap F (FreeAlgebra F X) (coeff 1 P)) := by sorry

end NCFactorClosure607.Circuits.Aux

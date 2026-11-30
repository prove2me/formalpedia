-- Prove2me | Theorems.hex_be.hex_24.Thm_OAI_ComplexCancellation_AffineModification_piece_even
-- name    : OAI.ComplexCancellation.AffineModification.piece_even
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:01:52.291092+00:00
-- url     : https://prove2.me/theorems/be249f82-eb14-4d6f-957d-0aa44ac6e4b0
-- title:
--   Elements of weight $2n$ in $R[\tau,V]/(\tau^2V-v)$ are the multiples $V^n s$ with $s\in R$
-- statement:
--   Let $R$ be a commutative ring (not necessarily a domain) and $v\in R$. Consider the $R$-algebra
--
--   $$
--   T_v=R[\tau,V]/(\tau^2V-v),
--   $$
--
--   graded by giving $\tau$ weight $-1$, $V$ weight $2$ and the elements of $R$ weight $0$. The relation $\tau^2V-v$ is weighted homogeneous of weight $0$, so the images $T_{v,e}$ in $T_v$ of the weighted-homogeneous polynomials of weight $e$ form a $\mathbb{Z}$-grading $T_v=\bigoplus_{e\in\mathbb{Z}}T_{v,e}$. Elements $s\in R$ are regarded as elements of $T_v$ through the structure map.
--
--   **Theorem.** Let $n\in\mathbb{N}$. Every element of weight $2n$ is $V^n$ times an element of $R$:
--
--   $$
--   r\in T_{v,2n}\ \Longrightarrow\ \exists\,s\in R:\ \ r=V^n\,s .
--   $$
--
--   Together with the analogous descriptions of the pieces of weight $-n$ (multiples of $\tau^n$) and $2n+1$ (multiples of $\tau V^{n+1}$), it shows that each graded piece of $T_v$ is generated over $R$ by a single monomial. In particular every homogeneous element of positive even weight is divisible by $V$, a fact used in the analysis of locally nilpotent derivations of such modifications.
--
--   **Formalization Note** $T_v$ is `AffineModification.T R v`, the quotient of `MvPolynomial (Fin 2) R` by `X 0 ^ 2 * X 1 - C v`; $\tau$ and $V$ are `τ R v` and `V R v`, the grading is `pieces R v` (the image of `weightedHomogeneousSubmodule R ![-1, 2]`), and $s\in R$ enters as `algebraMap R (T R v) s`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Algebra/AffineCancellation/ModificationGrading.lean#L68-L86

import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice
import Definitions.hex_39.hex_1c.Def_OAI_Algebra_AffineCancellation_PolynomialSlice
import Definitions.hex_af.hex_92.Def_OAI_Algebra_AffineCancellation_Modification
import Definitions.hex_52.hex_6b.Def_OAI_Algebra_AffineCancellation_Bundle
import Definitions.hex_b1.hex_bc.Def_OAI_Algebra_AffineCancellation_ModificationGrading

open OAI OAI.ComplexCancellation OAI.ComplexCancellation.AffineModification
open MvPolynomial
variable (R : Type*) [CommRing R] (v : R)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem OAI.ComplexCancellation.AffineModification.piece_even (n : ℕ) {r : T R v} (hr : r ∈ pieces R v (2*(n:ℤ))) :
    ∃ s : R, r=V R v^n*algebraMap R (T R v) s := by sorry

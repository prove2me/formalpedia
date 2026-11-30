-- Prove2me | Theorems.hex_d7.hex_cf.Thm_MixedCloning_Optimal_q_hom
-- name    : MixedCloning.Optimal.q_hom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:01.380161+00:00
-- url     : https://prove2.me/theorems/d7cfd8f9-f758-5c88-a1e6-cc0cd44cbb17
-- title:
--   Polynomial Schur representations are unital *-homomorphisms
-- statement:
--   Let $\lambda$ be a Young diagram and $d\ge 0$. Let $Q^d_\lambda\subseteq(\mathbb C^d)^{\otimes|\lambda|}$ be the Schur module of shape $\lambda$ (the image of the Young symmetrizer) and, for a $d\times d$ complex matrix $A$, let $q_\lambda(A)$ be the operator $A^{\otimes|\lambda|}$ restricted to $Q^d_\lambda$, written in a fixed orthonormal basis. Then for all $A,B$
--
--   $$q_\lambda(AB)=q_\lambda(A)\,q_\lambda(B),\qquad q_\lambda(I)=I,\qquad q_\lambda(A^\dagger)=q_\lambda(A)^\dagger,$$
--
--   and $A\mapsto q_\lambda(A)$ is continuous.
--
--   These are the basic structural facts that make $q_\lambda$ a polynomial representation of the matrix monoid, unitary on the unitary group; they are used throughout Section 3.4.
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; standard (Fulton–Harris §6.1).

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem q_hom (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) :
    (∀ A B : Op (Fin d), q L b (A * B) = q L b A * q L b B) ∧ q L b 1 = 1 ∧
    (∀ A : Op (Fin d), q L b Aᴴ = (q L b A)ᴴ) ∧ Continuous (fun A : Op (Fin d) => q L b A) := by sorry

end MixedCloning.Optimal

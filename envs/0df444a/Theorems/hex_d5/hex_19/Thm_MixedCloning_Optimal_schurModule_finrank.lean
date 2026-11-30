-- Prove2me | Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank
-- name    : MixedCloning.Optimal.schurModule_finrank
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:01.34563+00:00
-- url     : https://prove2.me/theorems/d5197c00-e483-5c76-b2ab-e21cae297850
-- title:
--   Dimension of the Schur module equals the number of semistandard tableaux
-- statement:
--   For every Young diagram $\lambda$ and every $d\ge0$,
--
--   $$\dim Q^d_\lambda = s_\lambda(1^d) = \#\{\text{semistandard Young tableaux of shape }\lambda\text{ with entries in }\{1,\dots,d\}\}.$$
--
--   This is the first half of Eq. (5) of the source (the second half being the hook-content formula). When $\lambda$ has more than $d$ rows both sides are $0$.
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Eq. (5), p. 14; Fulton–Harris Thm 6.3.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem schurModule_finrank (L : YoungDiagram) (d : ℕ) :
    Module.finrank ℂ (schurModule L d) = schurCount L d := by sorry

end MixedCloning.Optimal

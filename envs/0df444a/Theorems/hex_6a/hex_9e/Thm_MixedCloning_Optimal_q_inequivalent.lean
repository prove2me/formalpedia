-- Prove2me | Theorems.hex_6a.hex_9e.Thm_MixedCloning_Optimal_q_inequivalent
-- name    : MixedCloning.Optimal.q_inequivalent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:02.017437+00:00
-- url     : https://prove2.me/theorems/6a9ec936-c6a4-5ef4-b65a-87e5d05d4cb7
-- title:
--   Distinct shapes give inequivalent representations of U(d)
-- statement:
--   Let $\lambda\ne\mu$ be Young diagrams and $d\ge0$. If a linear map $T:Q^d_\mu\to Q^d_\lambda$ satisfies
--
--   $$q_\lambda(V)\,T=T\,q_\mu(V)\qquad\text{for all }V\in U(d),$$
--
--   then $T=0$. (If $|\lambda|\ne|\mu|$ this already follows from the action of scalar unitaries; if one of the diagrams has more than $d$ rows the corresponding module is zero.)
--
--   Together with irreducibility this gives uniqueness of the Gelfand–Tsetlin branching maps used in Section 3.4.1.
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Section 3.4.1, pp. 22–23.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem q_inequivalent (L M : YoungDiagram) (d : ℕ) (hLM : L ≠ M)
    (b : SchurBasis L d) (c : SchurBasis M d) (T : Matrix (SchurIndex L d) (SchurIndex M d) ℂ)
    (hT : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (V : Op (Fin d)) * T = T * q M c (V : Op (Fin d))) :
    T = 0 := by sorry

end MixedCloning.Optimal

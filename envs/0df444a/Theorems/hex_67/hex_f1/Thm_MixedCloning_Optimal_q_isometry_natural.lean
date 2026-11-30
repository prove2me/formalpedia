-- Prove2me | Theorems.hex_67.hex_f1.Thm_MixedCloning_Optimal_q_isometry_natural
-- name    : MixedCloning.Optimal.q_isometry_natural
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:49.405149+00:00
-- url     : https://prove2.me/theorems/67f11b55-a7d4-4ded-a7c1-e9a28c806fc2
-- title:
--   Naturality of Schur modules under isometries
-- statement:
--   Let $J:\mathbb C^r\to\mathbb C^D$ be an isometry ($J^\dagger J=I$). Then there is an isometry $K:Q^r_\lambda\to Q^D_\lambda$ (namely $J^{\otimes|\lambda|}$ restricted to $Q^r_\lambda$, in the given orthonormal bases) such that
--
--   $$K^\dagger K=I,\qquad KK^\dagger=q^D_\lambda(JJ^\dagger),$$
--
--   and for all matrices $A\in\mathbb C^{r\times r}$, $B\in\mathbb C^{D\times D}$ with $BJ=JA$,
--
--   $$q^D_\lambda(B)\,K=K\,q^r_\lambda(A).$$
--
--   In particular the range of $q^D_\lambda(P)$ for the coordinate projector $P$ onto $r$ basis vectors is a copy of $Q^r_\lambda$ on which $U(r)$ acts by $q^r_\lambda$; this is the identification used in Eq. (12)–(13).
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Eq. (12)–(13), pp. 22–24.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem q_isometry_natural (L : YoungDiagram) (D r : ℕ) (b : SchurBasis L D) (c : SchurBasis L r)
    (J : Matrix (Fin D) (Fin r) ℂ) (hJ : Jᴴ * J = 1) :
    ∃ K : Matrix (SchurIndex L D) (SchurIndex L r) ℂ, Kᴴ * K = 1 ∧ K * Kᴴ = q L b (J * Jᴴ) ∧
      ∀ (A : Op (Fin r)) (B : Op (Fin D)), B * J = J * A → q L b B * K = K * q L c A := by sorry

end MixedCloning.Optimal

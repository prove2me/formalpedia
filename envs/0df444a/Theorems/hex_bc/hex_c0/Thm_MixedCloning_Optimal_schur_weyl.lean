-- Prove2me | Theorems.hex_bc.hex_c0.Thm_MixedCloning_Optimal_schur_weyl
-- name    : MixedCloning.Optimal.schur_weyl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:15.447267+00:00
-- url     : https://prove2.me/theorems/bcc07881-194b-4cee-961b-a4e8dc2363b4
-- title:
--   Schur–Weyl decomposition of tensor powers in Schur-module coordinates
-- statement:
--   Let $n,d\ge0$ and fix an orthonormal basis of each Schur module $Q^d_\lambda$. There is a unitary
--
--   $$U_{\mathrm{Sch}}:(\mathbb C^d)^{\otimes n}\longrightarrow\bigoplus_{\lambda\vdash n,\ \ell(\lambda)\le d}\mathbb C^{\dim P_\lambda}\otimes Q^d_\lambda$$
--
--   such that for every $d\times d$ matrix $A$
--
--   $$U_{\mathrm{Sch}}\,A^{\otimes n}\,U_{\mathrm{Sch}}^\dagger=\bigoplus_{\lambda}I_{\dim P_\lambda}\otimes q_\lambda(A),$$
--
--   where $\dim P_\lambda=f^\lambda$ is the number of standard Young tableaux of shape $\lambda$.
--
--   This is Schur–Weyl duality (Eq. (2)–(4) of the source) in the concrete coordinates used by the lower-bound argument of Lemma 14.
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection. The multiplicity is `spechtDim L`, the number of standard fillings.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Eq. (2)–(4), pp. 13–14; proof of Lemma 14, p. 18.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem schur_weyl (n d : ℕ) (b : (L : YoungDiagram) → SchurBasis L d) :
    ∃ U : Matrix (Σ L : {L : YoungDiagram // L ∈ partitions n d},
        Fin (spechtDim L.val) × SchurIndex L.val d) (Word (Fin d) n) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ A : Op (Fin d), U * tensorPower n A * Uᴴ =
        (Matrix.blockDiagonal' (fun L : {L : YoungDiagram // L ∈ partitions n d} =>
          Matrix.kronecker (1 : Op (Fin (spechtDim L.val))) (q L.val (b L.val) A)) :
          Op (Σ L : {L : YoungDiagram // L ∈ partitions n d},
            Fin (spechtDim L.val) × SchurIndex L.val d)) := by sorry

end MixedCloning.Optimal

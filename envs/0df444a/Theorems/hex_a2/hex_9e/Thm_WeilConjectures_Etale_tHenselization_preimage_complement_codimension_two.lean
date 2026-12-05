-- Prove2me | Theorems.hex_a2.hex_9e.Thm_WeilConjectures_Etale_tHenselization_preimage_complement_codimension_two
-- name    : WeilConjectures.Etale.tHenselization_preimage_complement_codimension_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:34.325325+00:00
-- url     : https://prove2.me/theorems/a29e2b0c-0bae-5d67-b150-8ce165ac4d63
-- title:
--   The preimage of $V$ in $\operatorname{Spec}A\{t\}$ has complement of codimension two
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian local ring, $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$, and $U$ its preimage in $\operatorname{Spec}A\{t\}$. Then the complement of $U$ is the preimage of the complement of $V$, and $U$ has complement of codimension $\ge2$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 112.7 (tag 00ON), p. 269. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.1 (tag 07QM), p. 113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHenselization_preimage_complement_codimension_two
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A]
    [hNoetherian : IsNoetherianRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let B := THens A (maximalIdeal A)
    let q : Spec (.of B) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
    let U := q ⁻¹ᵁ V
    ((Set.univ : Set (Spec (.of B))) \ (U : Set (Spec (.of B)))) =
      q ⁻¹' ((Set.univ : Set (Spec (.of A))) \ (show Set (Spec (.of A)) from (V : Set (PrimeSpectrum A)))) ∧
    PrimeSpectrum.ComplementCodimAtLeastTwo U := by sorry

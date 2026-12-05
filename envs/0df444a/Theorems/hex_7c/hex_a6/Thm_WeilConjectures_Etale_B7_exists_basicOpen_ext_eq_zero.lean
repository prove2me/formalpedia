-- Prove2me | Theorems.hex_7c.hex_a6.Thm_WeilConjectures_Etale_B7_exists_basicOpen_ext_eq_zero
-- name    : WeilConjectures.Etale.B7.exists_basicOpen_ext_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:17.551204+00:00
-- url     : https://prove2.me/theorems/7ca60241-d268-59cc-81e5-c9feb24e942b
-- title:
--   Over an absolutely integrally closed ring, positive degree classes vanish on a basic open
-- statement:
--   Let $S$ be absolutely integrally closed, $O$ an open of $\operatorname{Spec}S$, $G$ an abelian sheaf on $(\operatorname{Spec}S)_{ét}$ and $\xi\in\operatorname{Ext}^{q+1}(\mathbb Z[O],G)$. For every point $P\in O$ there is $u\in S$ with $P\in D(u)\subseteq O$ such that the restriction of $\xi$ to $D(u)$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_2e.Def_WeilConjectures_Etale_OpenEtaleObjects

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Type u} [CommRing S]
local notation "𝕏" => Torsor.SpecR S

theorem WeilConjectures.Etale.B7.exists_basicOpen_ext_eq_zero (hS : IsAIC S) {O : (𝕏).Opens} {q : ℕ}
    {G : FiniteFields.Etale.SmallEtaleAbelianSheaf 𝕏}
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE O)) G (q + 1)) (P : 𝕏) (hP : P ∈ O) :
    ∃ u : S, P ∈ PrimeSpectrum.basicOpen u ∧ ∃ hle : (PrimeSpectrum.basicOpen u : (𝕏).Opens) ≤ O,
      (Ext.mk₀ ((freeSheafFunctor _).map (oHom hle))).comp ξ (zero_add _) = 0 := by sorry

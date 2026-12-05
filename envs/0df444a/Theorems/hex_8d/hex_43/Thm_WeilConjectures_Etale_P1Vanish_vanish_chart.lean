-- Prove2me | Theorems.hex_8d.hex_43.Thm_WeilConjectures_Etale_P1Vanish_vanish_chart
-- name    : WeilConjectures.Etale.P1Vanish.vanish_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:56.029318+00:00
-- url     : https://prove2.me/theorems/8d433665-4c44-5a20-9f5b-654e9ecfd985
-- title:
--   Vanishing on the reduction of an étale chart
-- statement:
--   Let $J$ be an acyclic abelian sheaf on $X_{ét}$ killed by some $n>0$, $u:\operatorname{Spec}B\to X$ étale and $K$ an ideal of $B$ such that restriction to the reduction of the henselization of $(B,K)$ is surjective on cohomology of torsion sheaves. For $g:T\to X$ factoring through an isomorphism $T\cong\operatorname{Spec}B/K$, all higher cohomology of $g^{*}J$ on $T$ vanishes.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H): the projective line over a henselian local ring, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_c2.Def_WeilConjectures_Etale_P1VanishChart

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.P1Vanish
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
open Henselization

theorem WeilConjectures.Etale.P1Vanish.vanish_chart {X : Scheme.{u}} {J : SmallEtaleAbelianSheaf X} {n : ℕ} (hn : 0 < n)
    (hJn : n • 𝟙 J = 0) (hJ : Acyclic J) {B : Type u} [CommRing B] (K : Ideal B)
    (hG : GabberHyp K) (u : Spec (CommRingCat.of B) ⟶ X) [Etale u] {T : Scheme.{u}}
    (e : T ⟶ Spec (CommRingCat.of (B ⧸ K))) [IsIso e] (g : T ⟶ X)
    (hg : e ≫ HenselPair.specMk K ≫ u = g) : Vanish T ((smallEtalePullback g).obj J) := by sorry

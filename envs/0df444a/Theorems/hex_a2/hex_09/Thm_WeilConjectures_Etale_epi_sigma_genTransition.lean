-- Prove2me | Theorems.hex_a2.hex_09.Thm_WeilConjectures_Etale_epi_sigma_genTransition
-- name    : WeilConjectures.Etale.epi_sigma_genTransition
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:10.570152+00:00
-- url     : https://prove2.me/theorems/a2097d2b-3c26-5117-bfc5-1010e25b125d
-- title:
--   The transitions from a jointly surjective étale family form an epimorphism
-- statement:
--   Let $a:V\to U$ be étale, $b_i:W_i\to V$ étale and jointly surjective, and $A$ an abelian group. The map $\coprod_i(b_ia)_!A\to a_!A$ induced by the transitions is an epimorphism of sheaves on $U$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8–6.2.9 (6.2.9.1), pp. 266–267; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.10 (tag 03PU), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.epi_sigma_genTransition {U V : Scheme.{0}} (a : V ⟶ U) [Etale a] {I : Type 1}
    (W : I → Scheme.{0}) (b : ∀ i, W i ⟶ V) [∀ i, Etale (b i)]
    (hsurj : ⋃ i, Set.range (b i).base = Set.univ) (A : Ab.{1})
    [HasCoproduct fun i ↦ (shriek (b i ≫ a)).obj (const (W i) A)] :
    Epi (Sigma.desc fun i ↦ genTransition a (b i) A) := by sorry

-- Prove2me | Theorems.hex_93.hex_e5.Thm_WeilConjectures_Etale_exists_finite_stratum
-- name    : WeilConjectures.Etale.exists_finite_stratum
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:11.362119+00:00
-- url     : https://prove2.me/theorems/93e55f3e-b59d-56a1-9180-c840bf3bd515
-- title:
--   A nonempty closed set contains a locally closed stratum over which an étale map is finite
-- statement:
--   Let $j:U\to X$ be étale, separated and quasi-compact, $X$ locally noetherian (universe $u$), and $Z\subseteq X$ a nonempty closed subset. There is an immersion $t:T\to X$ with nonempty image contained in $Z$, $Z\setminus t(T)$ closed, and $U\times_XT\to T$ finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 72.1 (tag 03S0): partition of $X$ over whose parts an étale $U\to X$ becomes finite, p. 120. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{u}} (j : U ⟶ X)
variable [Etale j] [IsSeparated j] [QuasiCompact j]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.exists_finite_stratum [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (hZ : (Z : Set X).Nonempty) :
    ∃ (T : Scheme.{u}) (t : T ⟶ X), IsImmersion t ∧ IsFinite (pullback.snd j t) ∧
      (Set.range t).Nonempty ∧ Set.range t ⊆ Z ∧ IsClosed ((Z : Set X) \ Set.range t) := by sorry

-- Prove2me | Theorems.hex_8e.hex_4d.Thm_WeilConjectures_CurveTrace_GroupAlgebra_exists_finite_injective_summand
-- name    : WeilConjectures.CurveTrace.GroupAlgebra.exists_finite_injective_summand
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:44.607871+00:00
-- url     : https://prove2.me/theorems/8e4d7b6c-832b-5d38-93c1-be8f757f2b2c
-- title:
--   Finite submodules of injective group-ring modules lie in finite injective ones
-- statement:
--   Let $G$ be a finite group, $n\ne0$, $I$ an injective $\mathbb Z/n[G]$-module (universe $1$) and $S\subseteq I$ a finite submodule. There is a finite injective submodule $T$ with $S\subseteq T\subseteq I$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory
variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (I : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) [CategoryTheory.Injective I]
  (S : Submodule (MonoidAlgebra (ZMod n) G) I) [Finite S]

theorem WeilConjectures.CurveTrace.GroupAlgebra.exists_finite_injective_summand :
    ∃ (T : Submodule (MonoidAlgebra (ZMod n) G) I), S ≤ T ∧
      Finite T ∧ Module.Injective (MonoidAlgebra (ZMod n) G) T := by sorry

-- Prove2me | Theorems.hex_88.hex_e0.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_lift
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:58.935149+00:00
-- url     : https://prove2.me/theorems/88e08f02-c58c-599e-848c-5855e1611f45
-- title:
--   An element of a tensor product comes from a finitely generated subalgebra
-- statement:
--   Every $y\in R\otimes_{R_0}B$ is the image of an element of $R\otimes_{R_0}T$ for some finitely generated $T\subseteq B$ containing a given finitely generated $T_0$.
-- source:
--   Auxiliary lemma of this formalization (limits of algebras, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.LimitDescent
open TensorProduct
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_lift {T₀ : Subalgebra R₀ B} (hT₀ : T₀.FG) (y : R ⊗[R₀] B) :
    ∃ (T : Subalgebra R₀ B) (_ : T₀ ≤ T), T.FG ∧ ∃ x : R ⊗[R₀] T, rmap (R := R) T.val x = y := by sorry

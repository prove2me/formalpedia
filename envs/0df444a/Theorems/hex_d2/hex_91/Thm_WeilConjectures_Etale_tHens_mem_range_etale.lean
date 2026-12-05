-- Prove2me | Theorems.hex_d2.hex_91.Thm_WeilConjectures_Etale_tHens_mem_range_etale
-- name    : WeilConjectures.Etale.tHens_mem_range_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.756308+00:00
-- url     : https://prove2.me/theorems/d2910d86-2710-5344-8ddb-202bac35c687
-- title:
--   Elements of $A\{t\}$ come from étale $A[t]$-algebras
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Every element of $A\{t\}$ lies in the image of an $A[t]$-algebra map from an étale $A[t]$-algebra.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHens_mem_range_etale (A : Type) [CommRing A] (I : Ideal A) (s : THens A I) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A[X] B) (_ : Algebra.Etale A[X] B)
      (φ : B →ₐ[A[X]] THens A I), s ∈ φ.range := by sorry

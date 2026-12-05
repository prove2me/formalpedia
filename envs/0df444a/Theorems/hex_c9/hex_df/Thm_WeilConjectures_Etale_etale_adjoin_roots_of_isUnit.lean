-- Prove2me | Theorems.hex_c9.hex_df.Thm_WeilConjectures_Etale_etale_adjoin_roots_of_isUnit
-- name    : WeilConjectures.Etale.etale_adjoin_roots_of_isUnit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:50.120199+00:00
-- url     : https://prove2.me/theorems/c9df9a2c-77a6-5b27-ae15-89d8d92e211a
-- title:
--   Adjoining n-th roots of units to a normal domain
-- statement:
--   Let $B$ be a noetherian integrally closed domain inside a field $F_2$, $n$ invertible in $B$, $b_k$ units ($k$ in a finite set) and $w_k\in F_2$ with $w_k^n=b_k$. Then $B[(w_k)_k]$ is étale over $B$, noetherian and integrally closed.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 163.9 (tag 033C), p. 454. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial

theorem WeilConjectures.Etale.etale_adjoin_roots_of_isUnit (B F₂ : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [Field F₂] [Algebra B F₂] [FaithfulSMul B F₂] (n : ℕ)
    (hn : IsUnit (n : B)) {κ : Type} [Finite κ] (b : κ → B) (hb : ∀ k, IsUnit (b k))
    (w : κ → F₂) (hw : ∀ k, w k ^ n = algebraMap B F₂ (b k)) :
    Algebra.Etale B (Algebra.adjoin B (Set.range w)) ∧
      IsNoetherianRing (Algebra.adjoin B (Set.range w)) ∧
      IsIntegrallyClosed (Algebra.adjoin B (Set.range w)) := by sorry

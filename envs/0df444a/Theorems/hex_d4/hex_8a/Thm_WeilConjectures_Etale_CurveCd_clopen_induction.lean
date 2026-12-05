-- Prove2me | Theorems.hex_d4.hex_8a.Thm_WeilConjectures_Etale_CurveCd_clopen_induction
-- name    : WeilConjectures.Etale.CurveCd.clopen_induction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:06.274689+00:00
-- url     : https://prove2.me/theorems/d48ad3e2-f12b-5bd2-999c-070007239502
-- title:
--   Induction over the clopen subsets of a noetherian scheme
-- statement:
--   Let $X$ be a noetherian scheme and $P$ a property of open subsets of $X$. Assume that $P(\varnothing)$ holds, that $P(W)$ holds for every clopen connected $W$, and that $P(A)$ and $P(B)$ imply $P(A\cup B)$ for disjoint clopen $A,B$. Then $P(W)$ holds for every clopen subset $W$ of $X$. (A clopen subset of a noetherian space is a finite disjoint union of connected components.)
-- source:
--   Noetherian topology (finitely many connected components); auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.clopen_induction {X : Scheme.{0}} [IsNoetherian X] (P : X.Opens → Prop) (hempty : P ⊥)
    (hconn : ∀ W : X.Opens, IsClopen (W : Set X) → _root_.IsConnected (W : Set X) → P W)
    (hsplit : ∀ A B : X.Opens, IsClopen (A : Set X) → IsClopen (B : Set X) → Disjoint A B →
      P A → P B → P (A ⊔ B)) :
    ∀ W : X.Opens, IsClopen (W : Set X) → P W := by sorry

-- Prove2me | Theorems.hex_8e.hex_48.Thm_UnrestrictedExtensionMP_equality_slice_exponential_rank
-- name    : UnrestrictedExtensionMP.equality_slice_exponential_rank
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T14:52:58.736338+00:00
-- url     : https://prove2.me/theorems/8e482870-2306-5700-b039-ec7c037bf4a5
-- title:
--   A single modus ponens on unrestricted extension assignments can expose exponential communication rank
-- statement:
--   Split two $m$-bit words $x,y$ between the parties. Put the extension bit $z$ on the left and use $0,1$ truth matrices over any field. Take the antecedent $A=z$, conclusion $B=z\lor[x=y]$, and implication $H=A\to B$. The pointwise modus ponens is valid and
--
--   $$\operatorname{rank} A=\operatorname{rank} H=1,\qquad \operatorname{rank} B=2^m.$$
--
--   The slice $z=0$ is the identity and the slice $z=1$ is constantly true. Transposition proves the same ranks with the parties interchanged. With the extension definition $z\leftrightarrow\top$, the identity slice uses illegal extension assignments. This does not assert a lower bound on proof length.
-- source:
--   Unrestricted-extension rank example, 1 December 2026, equality predicate and single modus-ponens calculation.

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Pi

theorem UnrestrictedExtensionMP.equality_slice_exponential_rank :
  ∀ (K : Type) [Field K] (m : ℕ),
    let X := Fin m → Bool
    let A : Matrix (Bool × X) X K := fun t _ => if t.1 then 1 else 0
    let H : Matrix (Bool × X) X K := fun t y => if t.1 = true → (t.1 = true ∨ t.2 = y) then 1 else 0
    let B : Matrix (Bool × X) X K := fun t y => if t.1 = true ∨ t.2 = y then 1 else 0
    (∀ t y, A t y = 1 → H t y = 1 → B t y = 1) ∧
      A.rank = 1 ∧ H.rank = 1 ∧ B.rank = 2^m ∧
      B.submatrix (fun x => (false,x)) id = 1 ∧ (∀ x y, B (true,x) y = 1) ∧
      A.transpose.rank = 1 ∧ H.transpose.rank = 1 ∧ B.transpose.rank = 2^m := by sorry

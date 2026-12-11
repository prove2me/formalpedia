-- Prove2me | Theorems.hex_d5.hex_13.Thm_AHU_Matrix_lemma_6_4
-- name    : AHU.Matrix.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:27.361727+00:00
-- url     : https://prove2.me/theorems/d513abe1-7709-559e-99a8-fef114b9c275
-- title:
--   Lemma 6.4 — Strassen: a 2 × 2 matrix product over any ring with 7 multiplications and 18 additions/subtractions
-- statement:
--   The product of two $2\times 2$ matrices with elements chosen from an arbitrary ring can be computed with $7$ multiplications and $18$ additions/subtractions: there is one well-formed straight-line computation, using exactly $7$ multiplications and exactly $18$ additions/subtractions, whose outputs are the entries of $AB$ for every (not necessarily commutative) ring $R$ and all $2\times 2$ matrices $A,B$ over $R$.
--
--   Differences from the source:
--   - generalization: for an arbitrary ring the product can be computed with 7 multiplications and 18 additions/subtractions → one straight-line computation, fixed before the ring, is correct over every ring; reason: the proof's computation (m₁, …, m₇ and the four sums) does not depend on the ring; the uniform statement implies the statement for each ring
--   - encoding: 'computed with' operations → StraightLineProgram over +, −, × without constants; mulCount = 7, addSubCount = 18 exactly; rings R : Type; reason: the straight-line model in which the proof counts; exact counts are those of the proof and imply 'at most'
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 6.4, p. 230

import Mathlib
import Definitions.hex_e8.hex_80.Def_AHU_Matrix_StraightLineProgram

namespace AHU.Matrix

/-- Lemma 6.4 (p. 230), Aho, Hopcroft & Ullman (1974): the product of two `2 × 2` matrices with
elements chosen from an arbitrary ring can be computed with 7 multiplications and 18
additions/subtractions. One straight-line computation, using exactly 7 multiplications and
exactly 18 additions/subtractions, returns `AB` for every (not necessarily commutative) ring and
all `2 × 2` matrices `A, B`. -/
theorem lemma_6_4 :
    ∃ π : StraightLineProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2),
      ComputesProduct 2 π ∧ π.mulCount = 7 ∧ π.addSubCount = 18 := by sorry

end AHU.Matrix

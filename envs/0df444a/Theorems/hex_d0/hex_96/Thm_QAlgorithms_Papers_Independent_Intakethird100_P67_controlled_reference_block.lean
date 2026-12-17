-- Prove2me | Theorems.hex_d0.hex_96.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_controlled_reference_block
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.controlled_reference_block
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T06:35:08.812965+00:00
-- url     : https://prove2.me/theorems/d0960228-9ad4-5ed1-8148-13b7495cb057
-- title:
--   A controlled partial swap in sample coordinates and the exact ideal reflection after m pulses
-- statement:
--   Let $I$ index the system and the reference, and let a Boolean function on a work basis $K$ control their swap $W$. Let $v$ be a unit vector, $E$ insertion of $v$ as the last register, $o$ a chosen reference coordinate, and $\theta=\pi/m$ for a positive integer $m$. Write $F$ for the diagonal that is minus one on the inactive branch and one on the active branch.
--
--   There exist a unitary $U$ with column $o$ equal to $v$ and a Hermitian involution $S$ with idempotent $(o,o)$ block $P$. The ideal pulses obey
--   $$F[I+(e^{i\theta}-1)P]^m=R,$$
--   where $R$ applies the sample reflection on the active branch and identity elsewhere. Also $F$ is unitary. For every subsequent operator $B$ on system and work, the input columns at $o$ of $(B\otimes I)(\cos\theta\,I+i\sin\theta\, S)$ equal
--   $$(B\otimes U^\dagger)(\cos\theta\,I+i\sin\theta\, W)E.$$
--   Thus the sample basis is needed only for the mathematical description of the discarded reference.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, Appendix C, pp. 19–21, Eqs. (C5)–(C9). Derived finite-dimensional identity for a pure reference. It retains the inactive phase in (C7) and corrects it after the block.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem controlled_reference_block (c : K → Bool) (v : EuclideanSpace ℂ I) (hv : IsState v)
    (o : I) (m : ℕ) (hm : 1 ≤ m) :
    let D := I × K
    let z := fun x : D => (x,o)
    let θ := Real.pi / m
    let W : Matrix (D × I) (D × I) ℂ := Matrix.of fun x y =>
      if x = (if c y.1.2 then ((y.2,y.1.2),y.1.1) else y) then 1 else 0
    let E : Matrix (D × I) D ℂ := Matrix.of fun x y => if x.1 = y then v x.2 else 0
    let F : Matrix D D ℂ := Matrix.diagonal fun x => if c x.2 then 1 else -1
    let R : Matrix D D ℂ := Matrix.of fun x y => if x.2 = y.2 then
      if c x.2 then sampleReflection v x.1 y.1 else (1 : Matrix I I ℂ) x.1 y.1 else 0
    ∃ (U : Matrix I I ℂ) (S : Matrix (D × I) (D × I) ℂ),
      let P := S.submatrix z z
      U ∈ unitary _ ∧ (∀ x, U x o = v x) ∧ Sᴴ = S ∧ S * S = 1 ∧ P * P = P ∧
      F ∈ unitary _ ∧
      F * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P)^m = R ∧
      ∀ B : Matrix D D ℂ,
        ((B ⊗ₖ (1 : Matrix I I ℂ)) *
          ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S)).submatrix id z =
        ((B ⊗ₖ Uᴴ) * ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • W)) * E := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end

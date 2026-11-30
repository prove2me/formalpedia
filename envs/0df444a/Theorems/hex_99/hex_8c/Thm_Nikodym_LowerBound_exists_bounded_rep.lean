-- Prove2me | Theorems.hex_99.hex_8c.Thm_Nikodym_LowerBound_exists_bounded_rep
-- name    : Nikodym.LowerBound.exists_bounded_rep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:53:04.539028+00:00
-- url     : https://prove2.me/theorems/998c29cb-88c8-5108-8c43-b88be4e47620
-- title:
--   Lower Bound: exists bounded rep
-- statement:
--   Blueprint G01: for every `r` and every `f ∈ P_d`, there is a polynomial `f'` of total degree at
--   most `U = q (r - 1) + d (q - 1)` with `f ≡ f'` modulo `J ^ r`. (For `r = 0` the statement is
--   trivial, so no hypothesis `1 ≤ r` is needed.)
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L218-L232
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L218-L232

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.exists_bounded_rep (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (r : ℕ) (f : MvPolynomial (Fin d) K) :
    ∃ f' ∈ restrictTotalDegree (Fin d) K (q * (r - 1) + d * (q - 1)),
      f - f' ∈ gridIdeal g ^ r := by sorry

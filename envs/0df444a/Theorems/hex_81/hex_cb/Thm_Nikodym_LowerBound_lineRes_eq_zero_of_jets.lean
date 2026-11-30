-- Prove2me | Theorems.hex_81.hex_cb.Thm_Nikodym_LowerBound_lineRes_eq_zero_of_jets
-- name    : Nikodym.LowerBound.lineRes_eq_zero_of_jets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:05:51.40882+00:00
-- url     : https://prove2.me/theorems/81cb68ce-b8f9-56f2-9255-4404be71ad02
-- title:
--   Lower Bound: line Res eq zero of jets
-- statement:
--   Blueprint L02: a polynomial of total degree at most `r (q - 1) - 1` which lies in every
--   non-private jet along the line `T ↦ b + T v` restricts to the zero polynomial.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L67-L76
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L67-L76

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.lineRes_eq_zero_of_jets (b v : Fin d → F) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ) {g : MvPolynomial (Fin d) K}
    (hdeg : g.totalDegree ≤ r * (Fintype.card F - 1) - 1)
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    lineRes (liftPt b) (liftPt v) g = 0 := by sorry

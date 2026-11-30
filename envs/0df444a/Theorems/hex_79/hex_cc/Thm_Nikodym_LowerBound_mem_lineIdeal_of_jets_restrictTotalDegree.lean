-- Prove2me | Theorems.hex_79.hex_cc.Thm_Nikodym_LowerBound_mem_lineIdeal_of_jets_restrictTotalDegree
-- name    : Nikodym.LowerBound.mem_lineIdeal_of_jets_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:40:33.035141+00:00
-- url     : https://prove2.me/theorems/79ccde4c-3b71-51be-9c16-58a390a8c586
-- title:
--   Lower Bound: mem line Ideal of jets restrict Total Degree
-- statement:
--   Blueprint L02: the membership form of `lineRes_eq_zero_of_jets_restrictTotalDegree`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L99-L106
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L99-L106

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.mem_lineIdeal_of_jets_restrictTotalDegree (b v : Fin d → F)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ)
    {g : MvPolynomial (Fin d) K}
    (hdeg : g ∈ restrictTotalDegree (Fin d) K (r * (Fintype.card F - 1) - 1))
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    g ∈ lineIdeal (liftPt b) (liftPt v) := by sorry

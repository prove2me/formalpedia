-- Prove2me | Theorems.hex_4b.hex_cc.Thm_Nikodym_LowerBound_PrivateFamily_sup_span_ne_top
-- name    : Nikodym.LowerBound.PrivateFamily.sup_span_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:48:09.70148+00:00
-- url     : https://prove2.me/theorems/4bcc5314-dfab-49f4-af8f-5d5923a60fa9
-- title:
--   Private Family: sup span ne top
-- statement:
--   Blueprint C06: if `I` is contained in every line ideal of a nonempty private family and `g`
--   vanishes on every line of the family, then `I + (g)` is a proper ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L53-L58
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L53-L58

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.sup_span_ne_top {I : Ideal (MvPolynomial (Fin d) K)} [Nonempty E]
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) {g : MvPolynomial (Fin d) K}
    (hg : ∀ e, g ∈ P.lineIdeal (K := K) e) : I ⊔ Ideal.span {g} ≠ ⊤ := by sorry

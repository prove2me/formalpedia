-- Prove2me | Theorems.hex_56.hex_d0.Thm_Nikodym_LowerBound_PrivateFamily_exists_component_family
-- name    : Nikodym.LowerBound.PrivateFamily.exists_component_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:43.473211+00:00
-- url     : https://prove2.me/theorems/56d0c600-1282-5c21-b034-f1af026b0acc
-- title:
--   Private Family: exists component family
-- statement:
--   Blueprint C06 + C07, packaged for the induction of node C09: the selected component `J` carries
--   the private subfamily `P.restrict s` of `#s > 0` lines, with `L · deg J ≤ #s · (T · deg I)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L97-L107
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L97-L107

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

theorem Nikodym.LowerBound.PrivateFamily.exists_component_family (H : AlgebraInterface K d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hk : 2 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) [Nonempty E]
    {g : MvPolynomial (Fin d) K} {T : ℕ} (hgI : g ∉ I) (hgT : g.totalDegree ≤ T)
    (hg : ∀ e, g ∈ P.lineIdeal (K := K) e) :
    ∃ (J : Ideal (MvPolynomial (Fin d) K)) (s : Finset E),
      J.IsPrime ∧ quotDim J + 1 = quotDim I ∧ 0 < degree J ∧ 0 < #s ∧
      (∀ e : s, J ≤ (P.restrict s).lineIdeal (K := K) e) ∧
      Fintype.card E * degree J ≤ #s * (T * degree I) := by sorry

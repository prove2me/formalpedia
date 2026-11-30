-- Prove2me | Theorems.hex_b1.hex_be.Thm_LiCriterion_two_sub_add_inv_eq_neg_sq_div
-- name    : LiCriterion.two_sub_add_inv_eq_neg_sq_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:33:18.424675+00:00
-- url     : https://prove2.me/theorems/b1be2f9c-a257-4d27-8702-16ca0ecf20ba
-- title:
--   Li Criterion: two sub add inv eq neg sq div
-- statement:
--   The Li Criterion construction uses the two sub add inv eq neg sq div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L48-L51
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L48-L51

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.two_sub_add_inv_eq_neg_sq_div (t : ℂ) (ht : t ≠ 0) :
    (2 : ℂ) - (t + t⁻¹) = -((t - 1) ^ 2) / t := by sorry

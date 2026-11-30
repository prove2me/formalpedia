-- Prove2me | Theorems.hex_52.hex_63.Thm_LiCriterion_paired_liTerm_eq_core
-- name    : LiCriterion.paired_liTerm_eq_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:17:05.714961+00:00
-- url     : https://prove2.me/theorems/5263122e-aa61-4c81-9f85-c3e215b1b75e
-- title:
--   Li Criterion: paired li Term eq core
-- statement:
--   The paired Li summand (at `z` and `1-z`) collapses to the genus‑1 core term.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L94-L106
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L94-L106

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.paired_liTerm_eq_core (m : ℕ) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    liTerm m ((1 : ℂ) - (1 : ℂ) / z) + liTerm m ((1 : ℂ) - (1 : ℂ) / (1 - z)) =
      core m ((1 : ℂ) - (1 : ℂ) / z) := by sorry

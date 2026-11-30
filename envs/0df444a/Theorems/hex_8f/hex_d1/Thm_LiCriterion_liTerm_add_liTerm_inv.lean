-- Prove2me | Theorems.hex_8f.hex_d1.Thm_LiCriterion_liTerm_add_liTerm_inv
-- name    : LiCriterion.liTerm_add_liTerm_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:32:52.123737+00:00
-- url     : https://prove2.me/theorems/8fd18770-4a17-4ff7-8117-7e49ae4a7e06
-- title:
--   Li Criterion: li Term add li Term inv
-- statement:
--   The Li Criterion construction uses the li Term add li Term inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L43-L46
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L43-L46

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.liTerm_add_liTerm_inv (m : ℕ) (w : ℂ) :
    liTerm m w + liTerm m w⁻¹ = core m w := by sorry

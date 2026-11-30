-- Prove2me | Theorems.hex_81.hex_17.Thm_LiCriterion_logDeriv_congr_of_eventuallyEq
-- name    : LiCriterion.logDeriv_congr_of_eventuallyEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:45:38.528482+00:00
-- url     : https://prove2.me/theorems/8117a15e-3c03-43cd-90f0-a859c9fdad1b
-- title:
--   Li Criterion: log Deriv congr of eventually Eq
-- statement:
--   The Li Criterion construction uses the log Deriv congr of eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L77-L81
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L77-L81

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion

theorem LiCriterion.logDeriv_congr_of_eventuallyEq (f g : ℂ → ℂ) (z : ℂ) (h : f =ᶠ[𝓝 z] g) :
    _root_.logDeriv f z = _root_.logDeriv g z := by sorry

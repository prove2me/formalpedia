-- Prove2me | Theorems.hex_71.hex_b1.Thm_LiCriterion_tendsto_norm_div_sub_atTop
-- name    : LiCriterion.tendsto_norm_div_sub_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:45:39.398644+00:00
-- url     : https://prove2.me/theorems/71b14636-6e97-4010-86eb-525a876aaffc
-- title:
--   Li Criterion: tendsto norm div sub at Top
-- statement:
--   The Li Criterion construction uses the tendsto norm div sub at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L114-L123
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L114-L123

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

theorem LiCriterion.tendsto_norm_div_sub_atTop (n : ℂ) (hn : n ≠ 0) (z0 : ℂ) :
    Tendsto (fun z => ‖n / (z - z0)‖) (𝓝[≠] z0) atTop := by sorry

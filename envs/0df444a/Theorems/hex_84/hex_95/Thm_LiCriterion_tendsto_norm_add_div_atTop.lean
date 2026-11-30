-- Prove2me | Theorems.hex_84.hex_95.Thm_LiCriterion_tendsto_norm_add_div_atTop
-- name    : LiCriterion.tendsto_norm_add_div_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:45:35.431851+00:00
-- url     : https://prove2.me/theorems/849566f9-89b2-4755-8b41-f209c2f5f201
-- title:
--   Li Criterion: tendsto norm add div at Top
-- statement:
--   The Li Criterion construction uses the tendsto norm add div at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L125-L140
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L125-L140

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

theorem LiCriterion.tendsto_norm_add_div_atTop (n : ℂ) (hn : n ≠ 0) (z0 : ℂ) (g : ℂ → ℂ)
    (hg : ∃ M, ∀ᶠ z in 𝓝[≠] z0, ‖g z‖ ≤ M) :
    Tendsto (fun z => ‖n / (z - z0) + g z‖) (𝓝[≠] z0) atTop := by sorry

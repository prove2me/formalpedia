-- Prove2me | Theorems.hex_d5.hex_9a.Thm_LiCriterion_tendsto_norm_inv_sub
-- name    : LiCriterion.tendsto_norm_inv_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:45:34.405804+00:00
-- url     : https://prove2.me/theorems/d59a956b-d388-4775-afbe-4f86d023e711
-- title:
--   Li Criterion: tendsto norm inv sub
-- statement:
--   The Li Criterion construction uses the tendsto norm inv sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L98-L112
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L98-L112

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

theorem LiCriterion.tendsto_norm_inv_sub (z0 : ℂ) : Tendsto (fun z : ℂ => ‖(z - z0)⁻¹‖) (𝓝[≠] z0) atTop := by sorry

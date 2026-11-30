-- Prove2me | Theorems.hex_60.hex_8c.Thm_LiCriterion_tendsto_atTop_sub_of_bounded
-- name    : LiCriterion.tendsto_atTop_sub_of_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:45:32.429778+00:00
-- url     : https://prove2.me/theorems/608ca163-e6d9-48ef-be44-90309c105c71
-- title:
--   Li Criterion: tendsto at Top sub of bounded
-- statement:
--   The Li Criterion construction uses the tendsto at Top sub of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L83-L96
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L83-L96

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

theorem LiCriterion.tendsto_atTop_sub_of_bounded {α : Type} [TopologicalSpace α] {l : Filter α}
    {f g : α → ℝ} (hf : Tendsto f l atTop) (hg : ∃ M, ∀ᶠ x in l, g x ≤ M) :
    Tendsto (fun x => f x - g x) l atTop := by sorry

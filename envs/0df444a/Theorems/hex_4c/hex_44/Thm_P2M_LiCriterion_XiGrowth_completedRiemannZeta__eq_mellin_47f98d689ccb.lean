-- Prove2me | Theorems.hex_4c.hex_44.Thm_P2M_LiCriterion_XiGrowth_completedRiemannZeta__eq_mellin_47f98d689ccb
-- name    : P2M_LiCriterion_XiGrowth_completedRiemannZeta__eq_mellin_47f98d689ccb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:10:15.147535+00:00
-- url     : https://prove2.me/theorems/4c446f42-7de2-5737-a690-c04507312587
-- title:
--   P2 M Li Criterion Xi Growth completed Riemann Zeta  eq mellin 47f98d689ccb: P2 M Li Criterion Xi Growth completed Riemann Zeta  eq mellin 47f98d689ccb
-- statement:
--   The P2 M Li Criterion Xi Growth completed Riemann Zeta  eq mellin 47f98d689ccb construction uses the P2 M Li Criterion Xi Growth completed Riemann Zeta  eq mellin 47f98d689ccb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L125-L126
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L125-L126

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem P2M_LiCriterion_XiGrowth_completedRiemannZeta__eq_mellin_47f98d689ccb (s : ℂ) :
    completedRiemannZeta₀ s = (mellin PR.f_modif (s / 2)) / 2 := by sorry

alias «LiCriterion».«XiGrowth».«completedRiemannZeta₀_eq_mellin» := P2M_LiCriterion_XiGrowth_completedRiemannZeta__eq_mellin_47f98d689ccb

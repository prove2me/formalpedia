-- Prove2me | Theorems.hex_8c.hex_9f.Thm_LiCriterion_rh_equiv_mathlib
-- name    : LiCriterion.rh_equiv_mathlib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:33.746074+00:00
-- url     : https://prove2.me/theorems/8c9fd119-07bd-41a5-ba1f-3ce40f9a3bba
-- title:
--   Li Criterion: rh equiv mathlib
-- statement:
--   The project-local critical-strip formulation of RH is equivalent to mathlib's
--   `RiemannHypothesis`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L27-L80
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L27-L80

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion

theorem LiCriterion.rh_equiv_mathlib :
    RiemannHypothesis ↔
      (∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1 / 2) := by sorry

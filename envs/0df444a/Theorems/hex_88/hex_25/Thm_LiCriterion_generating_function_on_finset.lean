-- Prove2me | Theorems.hex_88.hex_25.Thm_LiCriterion_generating_function_on_finset
-- name    : LiCriterion.generating_function_on_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:01:45.703163+00:00
-- url     : https://prove2.me/theorems/88256039-df53-4fe1-9e4b-1a877e754382
-- title:
--   Li Criterion: generating function on finset
-- statement:
--   The Li Criterion construction uses the generating function on finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1741-L1789
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1741-L1789

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.generating_function_on_finset
    (S : Finset ℂ) (hS0 : 0 ∉ S) (hS1 : ∀ ρ ∈ S, ρ ≠ (1 : ℂ)) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let fS := fun s => ∏ ρ ∈ S, (1 - s/ρ)
      let φS := fun w => fS (1/(1-w))
      logDeriv φS z
        = ∑ ρ ∈ S, (1/(1 - z) - 1/((1 - 1/ρ) - z)) := by sorry

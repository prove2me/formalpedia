-- Prove2me | Theorems.hex_85.hex_72.Thm_LiCriterion_generating_function_on_finiteZeros
-- name    : LiCriterion.generating_function_on_finiteZeros
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:10.854826+00:00
-- url     : https://prove2.me/theorems/85723b48-9dc6-5fca-bb16-8f3bdf053ac4
-- title:
--   Li Criterion: generating function on finite Zeros
-- statement:
--   The Li Criterion construction uses the generating function on finite Zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1795-L1827
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1795-L1827

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.generating_function_on_finiteZeros
    (T : Finset NontrivialZero) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let S : Finset ℂ := T.image (fun ρ => ρ.val)
      let fS := fun s => ∏ c ∈ S, (1 - s/c)
      let φS := fun w => fS (1/(1-w))
      logDeriv φS z
        = ∑ c ∈ S, (1/(1 - z) - 1/((1 - 1/c) - z)) := by sorry

-- Prove2me | Theorems.hex_61.hex_74.Thm_Eden_limiting_rates_of_lt_one
-- name    : Eden.limiting_rates_of_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:03:08.782709+00:00
-- url     : https://prove2.me/theorems/6174f4fb-a1d7-558e-b215-27f4b08746dd
-- title:
--   Eden: limiting rates of lt one
-- statement:
--   The Eden construction uses the limiting rates of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FactorLimits.lean#L68-L71
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FactorLimits.lean#L68-L71

import Definitions.hex_59.hex_1b.Def_Eden_RealTimeAverages
import Definitions.hex_a7.hex_c9.Def_Eden_GrowthRates
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_46.hex_26.Def_Eden_DerivativeDecomposition
import Definitions.hex_02.hex_44.Def_Eden_FactorLimits
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden

theorem Eden.limiting_rates_of_lt_one {s : ℝ} (hs : s < 1) :
    radialRate (limitingSquaredRadius s) = -2 ∧
      tangentialRate (limitingSquaredRadius s) = -2 := by sorry

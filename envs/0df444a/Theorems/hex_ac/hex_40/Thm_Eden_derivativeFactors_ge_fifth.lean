-- Prove2me | Theorems.hex_ac.hex_40.Thm_Eden_derivativeFactors_ge_fifth
-- name    : Eden.derivativeFactors_ge_fifth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:22:53.22435+00:00
-- url     : https://prove2.me/theorems/ac4081db-e718-516a-8af7-ce48434cc775
-- title:
--   Eden: derivative Factors ge fifth
-- statement:
--   The Eden construction uses the derivative Factors ge fifth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FactorBounds.lean#L74-L86
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FactorBounds.lean#L74-L86

import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_a7.hex_c9.Def_Eden_GrowthRates
import Definitions.hex_48.hex_d5.Def_Eden_SingularValues
import Definitions.hex_38.hex_fd.Def_Eden_FactorBounds
set_option autoImplicit true
noncomputable section
open Set
open Eden

theorem Eden.derivativeFactors_ge_fifth {c t : ℝ} (hc : 4 ≤ c) (ht : 0 ≤ t)
    {p : PhaseSpace} (hp : p ∈ attractor) (i : Fin 5) :
    Real.exp (-c * t) ≤ derivativeFactors c t p i := by sorry

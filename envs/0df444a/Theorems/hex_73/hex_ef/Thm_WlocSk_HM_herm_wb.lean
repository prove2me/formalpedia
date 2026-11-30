-- Prove2me | Theorems.hex_73.hex_ef.Thm_WlocSk_HM_herm_wb
-- name    : WlocSk.HM.herm_wb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:21:38.248759+00:00
-- url     : https://prove2.me/theorems/73efe32a-1cbd-5ead-84de-fe0ae78884eb
-- title:
--   HM: herm wb
-- statement:
--   The HM construction uses the herm wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L523-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L523-L530

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_5a.hex_9a.Thm_Formalism_FourierDecayAlt_P_B2x3_herm_wb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem WlocSk.HM.herm_wb (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) :
    herm (Hpk k r) z z = star ((Em k r)ᵀ *ᵥ z) ⬝ᵥ (Hb k *ᵥ ((Em k r)ᵀ *ᵥ z)) := by sorry

-- Prove2me | Theorems.hex_bb.hex_74.Thm_Formalism_L2_SG_Pf_WuDec_big_real
-- name    : Formalism.L2.SG.Pf.WuDec.big_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:16:19.472865+00:00
-- url     : https://prove2.me/theorems/bb744905-f19e-5d8e-a8e8-4dccd71a1481
-- title:
--   Wu Dec: big real
-- statement:
--   The Wu Dec construction uses the big real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUniqGen.lean#L440-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUniqGen.lean#L440-L533

import Mathlib
import Definitions.hex_d8.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniq
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Classical Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay

theorem Formalism.L2.SG.Pf.WuDec.big_real (x y N : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : N = 2 * x + y + 1) (hN1 : 1801 ≤ N) :
    120 * N ^ 3 ≤ 16 * N ^ 19 ∧
    2 * (2 * (x ^ 2 + x + 1)) * ((2 * x + y) * (x * (x - 1) + 2 * x * (y + 1) + x ^ 2) + 4 * (y + x) * (x + 1)) +
      4 * (y + x) * (x + 1) + 3 ≤ 16 * N ^ 19 / (8 * Real.sqrt (2 * (x + 1))) ∧
    9 * (x + 1) * N ^ 2 + 3 * (4 * (y + x) * (x + 1)) + 3 ≤ 16 * N ^ 19 / (8 * Real.sqrt (2 * (x + 1))) := by sorry

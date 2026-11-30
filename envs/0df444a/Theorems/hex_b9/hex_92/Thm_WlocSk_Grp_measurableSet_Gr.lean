-- Prove2me | Theorems.hex_b9.hex_92.Thm_WlocSk_Grp_measurableSet_Gr
-- name    : WlocSk.Grp.measurableSet_Gr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:11:25.76326+00:00
-- url     : https://prove2.me/theorems/b992fe44-fd83-5217-b60d-76e61918fcca
-- title:
--   Grp: measurable Set Gr
-- statement:
--   The Grp construction uses the measurable Set Gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L103-L104

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
open WlocSk.Grp
variable {k r : ℕ}

theorem WlocSk.Grp.measurableSet_Gr : MeasurableSet {x : Formalism.QuantumDeterminants.Mt k r | Matrix.of x ∈ Gr k r} := by sorry

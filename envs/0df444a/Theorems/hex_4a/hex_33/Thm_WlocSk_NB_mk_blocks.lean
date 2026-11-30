-- Prove2me | Theorems.hex_4a.hex_33.Thm_WlocSk_NB_mk_blocks
-- name    : WlocSk.NB.mk_blocks
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:22:09.336052+00:00
-- url     : https://prove2.me/theorems/4a33639a-68f5-53d3-85fe-fdeccd6b18a2
-- title:
--   NB: mk blocks
-- statement:
--   The NB construction uses the mk blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L384-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L384-L395

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}

theorem WlocSk.NB.mk_blocks {g : Mx k r} (hc : ColB g) : mkM (bA g) (bB g) (bC g) (bE g) (bF g) = g := by sorry

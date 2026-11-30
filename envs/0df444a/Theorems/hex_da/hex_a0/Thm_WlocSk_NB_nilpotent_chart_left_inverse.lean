-- Prove2me | Theorems.hex_da.hex_a0.Thm_WlocSk_NB_nilpotent_chart_left_inverse
-- name    : WlocSk.NB.nilpotent_chart_left_inverse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:01:45.407892+00:00
-- url     : https://prove2.me/theorems/daa0f1db-835c-50dc-a6b0-eaaca602a356
-- title:
--   NB: nilpotent chart left inverse
-- statement:
--   The NB construction uses the nilpotent chart left inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L511-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L511-L542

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

theorem WlocSk.NB.nilpotent_chart_left_inverse {g : Mx k r} (hg : g ∈ Nset k r) : phi0 (psiC g) (psiR g) = g := by sorry

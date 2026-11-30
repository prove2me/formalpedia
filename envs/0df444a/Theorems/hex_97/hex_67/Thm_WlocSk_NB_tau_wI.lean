-- Prove2me | Theorems.hex_97.hex_67.Thm_WlocSk_NB_tau_wI
-- name    : WlocSk.NB.tau_wI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:24:33.26103+00:00
-- url     : https://prove2.me/theorems/9767002f-5fac-5701-8a62-a70fef1b1be9
-- title:
--   NB: tau w I
-- statement:
--   The NB construction uses the tau w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L55-L56

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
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

theorem WlocSk.NB.tau_wI (j : Fin (k + 1)) : UnitaryGroupBasics.tau k r (wI k r j) = wI k r j := by sorry

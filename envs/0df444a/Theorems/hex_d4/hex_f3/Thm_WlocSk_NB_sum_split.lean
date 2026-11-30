-- Prove2me | Theorems.hex_d4.hex_f3.Thm_WlocSk_NB_sum_split
-- name    : WlocSk.NB.sum_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:16.686209+00:00
-- url     : https://prove2.me/theorems/d4f3bd98-52db-4f65-a048-99fd80b03f2b
-- title:
--   NB: sum split
-- statement:
--   The NB construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L41-L44

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Theorems.hex_46.hex_db.Thm_Formalism_MainNotions_BridgeLemma_sum_split
import Theorems.hex_7d.hex_5a.Thm_Formalism_SL_P_SphereChartDerivatives_sum_split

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

theorem WlocSk.NB.sum_split {β : Type*} [AddCommMonoid β] (f : Fin (2 * r + k + 1) → β) :
    ∑ l, f l = ∑ a, f (eI k r a) + ∑ j, f (wI k r j) + ∑ a, f (esI k r a) := by sorry

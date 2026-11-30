-- Prove2me | Theorems.hex_cc.hex_a3.Thm_WlocSk_Port_conjP_isClosedEmbedding
-- name    : WlocSk.Port.conjP_isClosedEmbedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:26:05.82638+00:00
-- url     : https://prove2.me/theorems/cca35db6-06bc-50bf-bf8f-c799ef735329
-- title:
--   Port: conj P is Closed Embedding
-- statement:
--   The Port construction uses the conj P is Closed Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SchurOrthogonalityRelations.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SchurOrthogonalityRelations.lean#L18-L40

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_d9.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SchurOrthogonalityRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WlocSk WlocSk.Port
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open PI.UpqRep
variable {n : ℕ} (ε : Fin n → Bool) (P : Matrix (Fin n) (Fin n) ℂ)

theorem WlocSk.Port.conjP_isClosedEmbedding (hP : IsUnit P) : IsClosedEmbedding (conjPrime₂ ε P) := by sorry

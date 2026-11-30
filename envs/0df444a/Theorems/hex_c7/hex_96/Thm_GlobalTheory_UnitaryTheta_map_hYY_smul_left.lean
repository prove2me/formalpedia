-- Prove2me | Theorems.hex_c7.hex_96.Thm_GlobalTheory_UnitaryTheta_map_hYY_smul_left
-- name    : GlobalTheory.UnitaryTheta.map_hYY_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:27.876592+00:00
-- url     : https://prove2.me/theorems/c7962850-9637-5cf9-921a-85b4f18ff939
-- title:
--   Unitary Theta: map h YY smul left
-- statement:
--   The Unitary Theta construction uses the map h YY smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAddHaarMeasurePi.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAddHaarMeasurePi.lean#L41-L47

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 MeasureTheory
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta

theorem GlobalTheory.UnitaryTheta.map_hYY_smul_left (D : D7) {N N' : ℕ} (z : D.host.K) (x y : Matrix (Fin N') (Fin N) D.host.E) :
    D.host.φ₀ ((hYY D (z • x) y : D.host.K) : D.host.E) =
      D.host.φ₀ (z : D.host.E) * D.host.φ₀ ((hYY D x y : D.host.K) : D.host.E) := by sorry

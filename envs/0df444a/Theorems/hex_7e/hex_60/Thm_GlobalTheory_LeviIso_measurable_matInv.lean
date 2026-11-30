-- Prove2me | Theorems.hex_7e.hex_60.Thm_GlobalTheory_LeviIso_measurable_matInv
-- name    : GlobalTheory.LeviIso.measurable_matInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:35:11.083761+00:00
-- url     : https://prove2.me/theorems/7e606e8e-e64c-5c91-82a3-5a42d87ca887
-- title:
--   Levi Iso: measurable mat Inv
-- statement:
--   The Levi Iso construction uses the measurable mat Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableUnitaryLeviBlockMap.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableUnitaryLeviBlockMap.lean#L11-L25

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_49.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableUnitaryLeviBlockMap
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ inUJ isClosedEmbeddingMatrix)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.measurable_matInv (m : ℕ) :
    Measurable fun x : Fin m → Fin m → ℂ => (fun r s => (Matrix.of x)⁻¹ r s : Fin m → Fin m → ℂ) := by sorry

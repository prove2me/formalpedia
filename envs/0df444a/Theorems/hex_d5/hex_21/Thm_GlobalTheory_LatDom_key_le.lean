-- Prove2me | Theorems.hex_d5.hex_21.Thm_GlobalTheory_LatDom_key_le
-- name    : GlobalTheory.LatDom.key_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:23:27.984819+00:00
-- url     : https://prove2.me/theorems/d521b682-5a53-4a8c-a923-7b9ea1db82ee
-- title:
--   Lat Dom: key le
-- statement:
--   The Lat Dom construction uses the key le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L332-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L332-L333

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.LatDom.key_le {x y : MatInf E j} : key x ≤ key y ↔ nrm x < nrm y ∨ nrm x = nrm y ∧ dir x ≤ dir y := by sorry

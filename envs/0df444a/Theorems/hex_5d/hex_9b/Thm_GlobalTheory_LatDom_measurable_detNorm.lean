-- Prove2me | Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
-- name    : GlobalTheory.LatDom.measurable_detNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:36:32.563413+00:00
-- url     : https://prove2.me/theorems/5d9b2db3-d71d-4998-beda-a22fdecaae7b
-- title:
--   Lat Dom: measurable det Norm
-- statement:
--   The Lat Dom construction uses the measurable det Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L40-L40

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

theorem GlobalTheory.LatDom.measurable_detNorm : Measurable (detNorm E j) := by sorry

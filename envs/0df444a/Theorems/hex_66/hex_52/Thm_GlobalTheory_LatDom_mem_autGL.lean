-- Prove2me | Theorems.hex_66.hex_52.Thm_GlobalTheory_LatDom_mem_autGL
-- name    : GlobalTheory.LatDom.mem_autGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:58:40.156185+00:00
-- url     : https://prove2.me/theorems/66529677-2303-5984-889f-21963d3f89da
-- title:
--   Lat Dom: mem aut GL
-- statement:
--   The Lat Dom construction uses the mem aut GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L177-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L177-L183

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

theorem GlobalTheory.LatDom.mem_autGL {Λ : Submodule (𝓞 E) (Fin j → E)} {x : MatInf E j} :
    x ∈ autGL E j Λ ↔ ∃ γ ∈ autSub Λ, x = emb γ := by sorry

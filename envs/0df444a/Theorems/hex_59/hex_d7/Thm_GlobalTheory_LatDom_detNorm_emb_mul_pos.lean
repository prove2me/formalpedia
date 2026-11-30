-- Prove2me | Theorems.hex_59.hex_d7.Thm_GlobalTheory_LatDom_detNorm_emb_mul_pos
-- name    : GlobalTheory.LatDom.detNorm_emb_mul_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:49:58.523791+00:00
-- url     : https://prove2.me/theorems/59d700c5-6746-5489-8947-b725d3b7080b
-- title:
--   Lat Dom: det Norm emb mul pos
-- statement:
--   The Lat Dom construction uses the det Norm emb mul pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L150-L153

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

theorem GlobalTheory.LatDom.detNorm_emb_mul_pos (γ : GL (Fin j) E) (x : MatInf E j) :
    0 < detNorm E j (emb γ * x) ↔ 0 < detNorm E j x := by sorry

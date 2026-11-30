-- Prove2me | Theorems.hex_be.hex_a9.Thm_GlobalTheory_LatDom_eq_of_emb_mul_eq
-- name    : GlobalTheory.LatDom.eq_of_emb_mul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:53.663131+00:00
-- url     : https://prove2.me/theorems/bea92845-813d-5131-9e18-8e997a20823c
-- title:
--   Lat Dom: eq of emb mul eq
-- statement:
--   The Lat Dom construction uses the eq of emb mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L155-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L155-L165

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

theorem GlobalTheory.LatDom.eq_of_emb_mul_eq {γ δ : GL (Fin j) E} {x : MatInf E j} (hx : 0 < detNorm E j x)
    (h : emb γ * x = emb δ * x) : γ = δ := by sorry

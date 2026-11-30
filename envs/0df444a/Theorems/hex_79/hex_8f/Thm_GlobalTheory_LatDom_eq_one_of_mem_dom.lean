-- Prove2me | Theorems.hex_79.hex_8f.Thm_GlobalTheory_LatDom_eq_one_of_mem_dom
-- name    : GlobalTheory.LatDom.eq_one_of_mem_dom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:59.535574+00:00
-- url     : https://prove2.me/theorems/798f00a7-4f4d-524c-8478-a437f052795e
-- title:
--   Lat Dom: eq one of mem dom
-- statement:
--   The Lat Dom construction uses the eq one of mem dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L375-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L375-L380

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

theorem GlobalTheory.LatDom.eq_one_of_mem_dom {Λ : Submodule (𝓞 E) (Fin j → E)} {x : MatInf E j} {γ : autSub Λ} (hx : x ∈ dom Λ)
    (h : emb (γ : GL (Fin j) E) * x ∈ dom Λ) : γ = 1 := by sorry

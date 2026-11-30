-- Prove2me | Theorems.hex_63.hex_1f.Thm_GlobalTheory_RatSpan_linInd_comp
-- name    : GlobalTheory.RatSpan.linInd_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:19.914211+00:00
-- url     : https://prove2.me/theorems/631fbf4b-870f-49f2-bfd4-147b1cf434fb
-- title:
--   Rat Span: lin Ind comp
-- statement:
--   The Rat Span construction uses the lin Ind comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImage.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImage.lean#L40-L51

import Mathlib
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open GlobalTheory GlobalTheory.RatSpan
variable {K' V' W : Type} [Field K'] [AddCommGroup V'] [Module K' V'] [AddCommGroup W] [Module ℂ W]
  {σ' : K' →+* ℂ} (j' : V' →ₛₗ[σ'] W)

theorem GlobalTheory.RatSpan.linInd_comp {ι' : Type} [Fintype ι'] (b' : Basis ι' K' V') (hb : LinearIndependent ℂ fun i => j' (b' i))
    {κ : Type} {x : κ → V'} (hx : LinearIndependent K' x) : LinearIndependent ℂ fun k => j' (x k) := by sorry

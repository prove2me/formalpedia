-- Prove2me | Theorems.hex_be.hex_ea.Thm_GlobalTheory_UnrTate_one_tmul_mem_locId
-- name    : GlobalTheory.UnrTate.one_tmul_mem_locId
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:31.353478+00:00
-- url     : https://prove2.me/theorems/beea7274-4ad1-5dd2-acd3-ec1818610353
-- title:
--   Unr Tate: one tmul mem loc Id
-- statement:
--   The Unr Tate construction uses the one tmul mem loc Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L110-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L110-L135

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.one_tmul_mem_locId {v : HeightOneSpectrum (𝓞 F)} {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) (z : E)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
      w.valuation E z ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞)) :
    (1 : Fv F v) ⊗ₜ[F] z ∈ GlobalTheory.SnMass.locId v 𝔞 := by sorry

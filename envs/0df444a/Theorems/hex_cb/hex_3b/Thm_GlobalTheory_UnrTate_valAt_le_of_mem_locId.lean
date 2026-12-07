-- Prove2me | Theorems.hex_cb.hex_3b.Thm_GlobalTheory_UnrTate_valAt_le_of_mem_locId
-- name    : GlobalTheory.UnrTate.valAt_le_of_mem_locId
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:20.742017+00:00
-- url     : https://prove2.me/theorems/cb3bbd17-4299-5b3d-9ca8-b61bc76ab6db
-- title:
--   Unr Tate: val At le of mem loc Id
-- statement:
--   The Unr Tate construction uses the val At le of mem loc Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealCountLeOrder.lean#L54-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealCountLeOrder.lean#L54-L69

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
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

theorem GlobalTheory.UnrTate.valAt_le_of_mem_locId (v : Pl F) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) {w : HeightOneSpectrum (𝓞 E)}
    (h : w.under (𝓞 F) = v) {y : Fv F v ⊗[F] E} (hy : y ∈ GlobalTheory.SnMass.locId v 𝔞) :
    valAt v w y ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞) := by sorry

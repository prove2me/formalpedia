-- Prove2me | Theorems.hex_50.hex_77.Thm_GlobalTheory_UnrTate_val_le_of_mem_locId
-- name    : GlobalTheory.UnrTate.val_le_of_mem_locId
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:57.404556+00:00
-- url     : https://prove2.me/theorems/50775e07-c858-5881-adc3-6f012ff9ccef
-- title:
--   Unr Tate: val le of mem loc Id
-- statement:
--   The Unr Tate construction uses the val le of mem loc Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L137-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L137-L162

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

theorem GlobalTheory.UnrTate.val_le_of_mem_locId {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.under (𝓞 F) = v) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {y : Fv F v ⊗[F] E}
    (hy : y ∈ GlobalTheory.SnMass.locId v 𝔞) :
    Valued.v (toCompl hw y) ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞) := by sorry

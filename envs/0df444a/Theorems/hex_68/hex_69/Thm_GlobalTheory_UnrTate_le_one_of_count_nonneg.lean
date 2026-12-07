-- Prove2me | Theorems.hex_68.hex_69.Thm_GlobalTheory_UnrTate_le_one_of_count_nonneg
-- name    : GlobalTheory.UnrTate.le_one_of_count_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:19.802393+00:00
-- url     : https://prove2.me/theorems/6869578f-055b-5e8f-a4cf-dcd4215d1c9e
-- title:
--   Unr Tate: le one of count nonneg
-- statement:
--   The Unr Tate construction uses the le one of count nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L32-L41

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

theorem GlobalTheory.UnrTate.le_one_of_count_nonneg {K : FractionalIdeal (𝓞 E)⁰ E} (hK : K ≠ 0)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), 0 ≤ FractionalIdeal.count E P K) : K ≤ 1 := by sorry

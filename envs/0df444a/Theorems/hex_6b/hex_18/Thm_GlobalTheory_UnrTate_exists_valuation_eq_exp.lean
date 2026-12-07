-- Prove2me | Theorems.hex_6b.hex_18.Thm_GlobalTheory_UnrTate_exists_valuation_eq_exp
-- name    : GlobalTheory.UnrTate.exists_valuation_eq_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:25.429484+00:00
-- url     : https://prove2.me/theorems/6b180fd6-7c78-55fb-9201-af93785b2137
-- title:
--   Unr Tate: exists valuation eq exp
-- statement:
--   The Unr Tate construction uses the exists valuation eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderExistsUnits.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderExistsUnits.lean#L38-L57

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_ae.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnits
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

theorem GlobalTheory.UnrTate.exists_valuation_eq_exp {E : Type} [Field E] [NumberField E] (S : Finset (HeightOneSpectrum (𝓞 E)))
    (k : HeightOneSpectrum (𝓞 E) → ℤ) :
    ∃ b : Eˣ, ∀ w ∈ S, w.valuation E (b : E) = WithZero.exp (-k w) := by sorry

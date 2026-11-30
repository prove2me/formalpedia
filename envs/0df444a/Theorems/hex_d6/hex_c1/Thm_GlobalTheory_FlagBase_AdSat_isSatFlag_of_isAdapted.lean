-- Prove2me | Theorems.hex_d6.hex_c1.Thm_GlobalTheory_FlagBase_AdSat_isSatFlag_of_isAdapted
-- name    : GlobalTheory.FlagBase.AdSat.isSatFlag_of_isAdapted
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:16:32.971844+00:00
-- url     : https://prove2.me/theorems/d6c1fb40-5139-500f-989b-96f2dc4d3772
-- title:
--   Ad Sat: is Sat Flag of is Adapted
-- statement:
--   The Ad Sat construction uses the is Sat Flag of is Adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSaturatedIsotropicFlagOfAdaptedBasis.lean#L14-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSaturatedIsotropicFlagOfAdaptedBasis.lean#L14-L131

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_32.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSaturatedIsotropicFlagOfAdaptedBasis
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
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.AdSat

theorem GlobalTheory.FlagBase.AdSat.isSatFlag_of_isAdapted (I I₀ : AutInst) (e : I₀.E ≃+* I.E) (xf : I.Gf) (a : ℕ) (j : Fin a → ℕ)
    (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (Λ : ∀ i, Submodule (𝓞 I.E) (Fin (j i) → I.E))
    (x₀ : I₀.Gf) (T T' : ∀ i, Matrix (Fin I.n) (Fin (j i)) I.E) (T₀ : Matrix (Fin I.n) (Fin I₀.n) I.E)
    (_hj : ∀ i, 1 ≤ j i) (h : IsAdapted I I₀ e xf j S Λ x₀ T T' T₀) :
    IsSatFlag I (lamX I (1, xf)) j S := by sorry

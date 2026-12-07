-- Prove2me | Theorems.hex_6c.hex_e8.Thm_GlobalTheory_FourierIsolation_coeff_zero_eq_zero
-- name    : GlobalTheory.FourierIsolation.coeff_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:35:35.51262+00:00
-- url     : https://prove2.me/theorems/6ce8832d-b7a4-5b60-a7aa-576df63e8a53
-- title:
--   Fourier Isolation: coeff zero eq zero
-- statement:
--   The Fourier Isolation construction uses the coeff zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L217-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L217-L291

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FourierIsolation

theorem GlobalTheory.FourierIsolation.coeff_zero_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (n : ℕ) (a : (Fin n → E) → ℂ), Summable a →
    (∀ z : Fin n → AE F E, ∑' ξ : Fin n → E, ψ (Algebra.trace (AF F) (AE F E) (∑ i, incV F ξ i * z i)) * a ξ = 0) →
    a 0 = 0 := by sorry

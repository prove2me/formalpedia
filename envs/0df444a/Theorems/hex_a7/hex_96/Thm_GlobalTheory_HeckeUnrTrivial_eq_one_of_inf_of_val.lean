-- Prove2me | Theorems.hex_a7.hex_96.Thm_GlobalTheory_HeckeUnrTrivial_eq_one_of_inf_of_val
-- name    : GlobalTheory.HeckeUnrTrivial.eq_one_of_inf_of_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:44:40.885196+00:00
-- url     : https://prove2.me/theorems/a796a301-07e5-5e0e-8a0e-0d4135f173df
-- title:
--   Hecke Unr Trivial: eq one of inf of val
-- statement:
--   The Hecke Unr Trivial construction uses the eq one of inf of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfInfOfVal.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfInfOfVal.lean#L18-L19

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Classical
open scoped ContDiff
open Formalism.L2.Host (HChar)
open GlobalTheory GlobalTheory.HeckeUnrTrivial

theorem GlobalTheory.HeckeUnrTrivial.eq_one_of_inf_of_val : ∀ (K : Type) [Field K] [NumberField K] (χ : HChar K), (∀ k : Kˣ, χ.inf k = 1) → (∀ v : HeightOneSpectrum (𝓞 K), χ.UnrAt v → χ.val v = 1) → χ = 1 := by sorry

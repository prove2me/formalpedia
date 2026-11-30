-- Prove2me | Theorems.hex_85.hex_ef.Thm_GlobalTheory_FixedNormCls_exists_finset_divisor_cover
-- name    : GlobalTheory.FixedNormCls.exists_finset_divisor_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:06.471605+00:00
-- url     : https://prove2.me/theorems/85efb217-5af3-57b5-ac2b-10bfb93c23f8
-- title:
--   Fixed Norm Cls: exists finset divisor cover
-- statement:
--   The Fixed Norm Cls construction uses the exists finset divisor cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L216-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L216-L249

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls

theorem GlobalTheory.FixedNormCls.exists_finset_divisor_cover (L : Type) [Field L] [NumberField L] :
    ∃ F : Finset (HeightOneSpectrum (𝓞 L) → ℤ), ∀ n : HeightOneSpectrum (𝓞 L) → ℤ,
      (∀ᶠ w in Filter.cofinite, n w = 0) → ∃ f ∈ F, ∃ z : L, z ≠ 0 ∧ ∀ w, n w = f w + ord w z := by sorry

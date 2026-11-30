-- Prove2me | Theorems.hex_b9.hex_08.Thm_GlobalTheory_FixedNormCls_count_finprod_primeUnit
-- name    : GlobalTheory.FixedNormCls.count_finprod_primeUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:05.984316+00:00
-- url     : https://prove2.me/theorems/b9088a9e-8aad-5325-9817-552678513121
-- title:
--   Fixed Norm Cls: count finprod prime Unit
-- statement:
--   The Fixed Norm Cls construction uses the count finprod prime Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L170-L181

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

theorem GlobalTheory.FixedNormCls.count_finprod_primeUnit {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (n : HeightOneSpectrum R → ℤ) (hn : ∀ᶠ v in Filter.cofinite, n v = 0)
    (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v ((∏ᶠ w, primeUnit (K := K) w ^ n w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = n v := by sorry

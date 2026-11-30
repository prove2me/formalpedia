-- Prove2me | Theorems.hex_8a.hex_da.Thm_GlobalTheory_FixedNormCls_exists_rat_of_divisor
-- name    : GlobalTheory.FixedNormCls.exists_rat_of_divisor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:56:24.972771+00:00
-- url     : https://prove2.me/theorems/8ada244e-d58a-5522-894c-e70cd7ca84f7
-- title:
--   Fixed Norm Cls: exists rat of divisor
-- statement:
--   The Fixed Norm Cls construction uses the exists rat of divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L201-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L201-L214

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

theorem GlobalTheory.FixedNormCls.exists_rat_of_divisor (n : HeightOneSpectrum ℤ → ℤ) (hn : ∀ᶠ v in Filter.cofinite, n v = 0) :
    ∃ Q : ℚ, Q ≠ 0 ∧ ∀ v : HeightOneSpectrum ℤ, -WithZero.log (v.valuation ℚ Q) = n v := by sorry

-- Prove2me | Theorems.hex_c8.hex_5b.Thm_GlobalTheory_FixedNormCls_finite_under
-- name    : GlobalTheory.FixedNormCls.finite_under
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:47:14.410145+00:00
-- url     : https://prove2.me/theorems/c85b8cb8-5dc4-52ac-8e9a-631fc563c96b
-- title:
--   Fixed Norm Cls: finite under
-- statement:
--   The Fixed Norm Cls construction uses the finite under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L264-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L264-L276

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

theorem GlobalTheory.FixedNormCls.finite_under (L : Type) [Field L] [NumberField L] (T : Finset (HeightOneSpectrum ℤ)) :
    {w : HeightOneSpectrum (𝓞 L) | w.under ℤ ∈ T}.Finite := by sorry

-- Prove2me | Theorems.hex_bd.hex_a9.Thm_GlobalTheory_FixedNormCls_key_tmul
-- name    : GlobalTheory.FixedNormCls.key_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:47:15.802406+00:00
-- url     : https://prove2.me/theorems/bda9986f-e8a3-5af5-a358-27ca36fcc55e
-- title:
--   Fixed Norm Cls: key tmul
-- statement:
--   The Fixed Norm Cls construction uses the key tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L21-L24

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

theorem GlobalTheory.FixedNormCls.key_tmul {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (a x y q : L) :
    ((1 : K) ⊗ₜ[ℚ] a) * ((1 : K) ⊗ₜ[ℚ] q * ((1 : K) ⊗ₜ[ℚ] x * (1 : K) ⊗ₜ[ℚ] y)) - 1 = (1 : K) ⊗ₜ[ℚ] (a * (q * (x * y)) - 1) := by sorry

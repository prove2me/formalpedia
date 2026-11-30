-- Prove2me | Theorems.hex_bf.hex_64.Thm_GlobalTheory_FixedNormCls_ord_mul
-- name    : GlobalTheory.FixedNormCls.ord_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:47:05.886585+00:00
-- url     : https://prove2.me/theorems/bf64f847-2504-5b05-a24f-b3ac99bdef4b
-- title:
--   Fixed Norm Cls: ord mul
-- statement:
--   The Fixed Norm Cls construction uses the ord mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L95-L99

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

theorem GlobalTheory.FixedNormCls.ord_mul {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0)
    (hy : y ≠ 0) : ord w (x * y) = ord w x + ord w y := by sorry

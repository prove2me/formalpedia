-- Prove2me | Theorems.hex_96.hex_37.Thm_GlobalTheory_FinRingNorm_field_case
-- name    : GlobalTheory.FinRingNorm.field_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:20.665142+00:00
-- url     : https://prove2.me/theorems/9637db1d-af4d-569d-8440-deb1687cb567
-- title:
--   Fin Ring Norm: field case
-- statement:
--   The Fin Ring Norm construction uses the field case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L8-L20

import Mathlib
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntRing
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain GlobalTheory.TauNorm Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRingNorm

theorem GlobalTheory.FinRingNorm.field_case (F : Type) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (d s : F) (hd : d ≠ 0) :
    ∃ a b : F, a ^ 2 - d * b ^ 2 = s := by sorry

-- Prove2me | Theorems.hex_49.hex_2f.Thm_GlobalTheory_Shin_RegNorm_geom_mul
-- name    : GlobalTheory.Shin.RegNorm.geom_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:10:57.738362+00:00
-- url     : https://prove2.me/theorems/492f6a93-5ddd-5e54-8a8b-c5120f24e859
-- title:
--   Reg Norm: geom mul
-- statement:
--   The Reg Norm construction uses the geom mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlphaKernelDerivativeVanishes.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlphaKernelDerivativeVanishes.lean#L7-L18

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaKernelDerivativeVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.RegNorm

theorem GlobalTheory.Shin.RegNorm.geom_mul (q m l : ℕ) (hq : 0 < q) :
    (q ^ m - 1) * ∑ i ∈ Finset.range l, q ^ (m * i) = (q ^ l) ^ m - 1 := by sorry

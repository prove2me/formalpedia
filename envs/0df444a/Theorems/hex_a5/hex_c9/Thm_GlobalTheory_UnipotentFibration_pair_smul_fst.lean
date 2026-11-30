-- Prove2me | Theorems.hex_a5.hex_c9.Thm_GlobalTheory_UnipotentFibration_pair_smul_fst
-- name    : GlobalTheory.UnipotentFibration.pair_smul_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:57:36.187268+00:00
-- url     : https://prove2.me/theorems/a5c9b8f5-011b-4a05-b744-678fdbb07c91
-- title:
--   Unipotent Fibration: pair smul fst
-- statement:
--   The Unipotent Fibration construction uses the pair smul fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L45-L46

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}

theorem GlobalTheory.UnipotentFibration.pair_smul_fst (g : pairGroup P N hnorm) (z : N × G) :
    ((g • z).1 : G) = (g.1.1 : G) * z.1.1 * (g.1.2 : G)⁻¹ := by sorry

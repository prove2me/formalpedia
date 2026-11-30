-- Prove2me | Theorems.hex_d3.hex_68.Thm_GlobalTheory_K4_LevNormal_normal_of_fixed
-- name    : GlobalTheory.K4.LevNormal.normal_of_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:01.052921+00:00
-- url     : https://prove2.me/theorems/d368724d-4a73-5aee-884e-0ec9ef27cbdf
-- title:
--   Lev Normal: normal of fixed
-- statement:
--   The Lev Normal construction uses the normal of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgebraicOfJKMem.lean#L11-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgebraicOfJKMem.lean#L11-L59

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.LevNormal
open GlobalTheory.KZ

theorem GlobalTheory.K4.LevNormal.normal_of_fixed (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (h : ∀ x : L, (∀ σ : L ≃ₐ[F] L, σ x = x) → x ∈ Set.range (algebraMap F L)) : Normal F L := by sorry

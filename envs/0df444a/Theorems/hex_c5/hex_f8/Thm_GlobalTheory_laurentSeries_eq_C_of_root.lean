-- Prove2me | Theorems.hex_c5.hex_f8.Thm_GlobalTheory_laurentSeries_eq_C_of_root
-- name    : GlobalTheory.laurentSeries_eq_C_of_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:22.432246+00:00
-- url     : https://prove2.me/theorems/c5f874b0-7ba5-559d-8fcf-634a2347f65c
-- title:
--   Global Theory: laurent Series eq C of root
-- statement:
--   The Global Theory construction uses the laurent Series eq C of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesAlgebraicConstant.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesAlgebraicConstant.lean#L18-L31

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesAlgebraicConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.laurentSeries_eq_C_of_root : ∀ (k : Type) [Field k] (f : LaurentSeries k),
    (∃ P : k[X], P ≠ 0 ∧ eval₂ HahnSeries.C f P = 0) → ∃ c : k, f = HahnSeries.C c := by sorry

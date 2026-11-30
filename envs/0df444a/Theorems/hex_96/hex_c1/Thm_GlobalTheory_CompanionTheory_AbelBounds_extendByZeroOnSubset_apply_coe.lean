-- Prove2me | Theorems.hex_96.hex_c1.Thm_GlobalTheory_CompanionTheory_AbelBounds_extendByZeroOnSubset_apply_coe
-- name    : GlobalTheory.CompanionTheory.AbelBounds.extendByZeroOnSubset_apply_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:20:43.482807+00:00
-- url     : https://prove2.me/theorems/96c168cd-3f6b-4be0-acda-60c43096549e
-- title:
--   Abel Bounds: extend By Zero On Subset apply coe
-- statement:
--   The Abel Bounds construction uses the extend By Zero On Subset apply coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L61-L62

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbelBounds

theorem GlobalTheory.CompanionTheory.AbelBounds.extendByZeroOnSubset_apply_coe {N : ℕ} (f : Fin N → ℝ) (k : Fin N) : ext0 f k = f k := by sorry

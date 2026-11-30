-- Prove2me | Theorems.hex_d8.hex_94.Thm_GlobalTheory_AnPer_Hol_fn_comap
-- name    : GlobalTheory.AnPer.Hol.fn_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:24.5693+00:00
-- url     : https://prove2.me/theorems/d89468a8-e34e-4a1a-877b-871a81640f5a
-- title:
--   Hol: fn comap
-- statement:
--   The Hol construction uses the fn comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FderivFnCongr.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FderivFnCongr.lean#L157-L161

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E'']
open GlobalTheory.AnPer.Hol
variable {W : Opens E} {W' : Opens E'} {W'' : Opens E''}
set_option autoImplicit false
open TopologicalSpace Filter Topology
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E'']
variable {W : Opens E} {W' : Opens E'} {W'' : Opens E''}

theorem GlobalTheory.AnPer.Hol.fn_comap (Φ : E' → E) (hΦ : AnalyticOnNhd ℂ Φ W') (h : ∀ p ∈ W', Φ p ∈ W)
    (f : _root_.GlobalTheory.AnPer.Hol W) {p : E'} (hp : p ∈ W') :
    (_root_.GlobalTheory.AnPer.Hol.comap Φ hΦ h f).fn p = f.fn (Φ p) := by sorry

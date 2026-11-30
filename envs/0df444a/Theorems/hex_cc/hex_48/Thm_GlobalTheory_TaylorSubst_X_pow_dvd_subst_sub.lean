-- Prove2me | Theorems.hex_cc.hex_48.Thm_GlobalTheory_TaylorSubst_X_pow_dvd_subst_sub
-- name    : GlobalTheory.TaylorSubst.X_pow_dvd_subst_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:07.252663+00:00
-- url     : https://prove2.me/theorems/cc48d46a-bc9e-437e-b359-a85cee5b5b34
-- title:
--   Taylor Subst: X pow dvd subst sub
-- statement:
--   The Taylor Subst construction uses the X pow dvd subst sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L32-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L32-L60

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]

theorem GlobalTheory.TaylorSubst.X_pow_dvd_subst_sub (χ u v : PowerSeries k) (n : ℕ)
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0)
    (huv : (PowerSeries.X : PowerSeries k) ^ n ∣ u - v) :
    (PowerSeries.X : PowerSeries k) ^ n ∣
      (χ.subst u : PowerSeries k) - (χ.subst v : PowerSeries k) := by sorry

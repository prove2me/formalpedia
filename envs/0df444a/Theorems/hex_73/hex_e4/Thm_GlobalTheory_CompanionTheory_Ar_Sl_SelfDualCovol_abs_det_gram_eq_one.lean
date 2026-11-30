-- Prove2me | Theorems.hex_73.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_abs_det_gram_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.abs_det_gram_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:11:20.094501+00:00
-- url     : https://prove2.me/theorems/73e46bd3-5d49-46a5-ad5b-0fb4b59850d5
-- title:
--   Self Dual Covol: abs det gram eq one
-- statement:
--   The Self Dual Covol construction uses the abs det gram eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L106-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L106-L148

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol

theorem GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.abs_det_gram_eq_one {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (bR : Module.Basis ι ℝ V)
    (hdet : (Matrix.of fun i j => E (bR i) (bR j)).det ≠ 0)
    (hint : ∀ i j, ∃ k : ℤ, E (bR i) (bR j) = k)
    (hself : ∀ w, (∀ j, ∃ k : ℤ, E w (bR j) = k) → ∀ i, ∃ k : ℤ, bR.repr w i = k) :
    |(Matrix.of fun i j => E (bR i) (bR j)).det| = 1 := by sorry

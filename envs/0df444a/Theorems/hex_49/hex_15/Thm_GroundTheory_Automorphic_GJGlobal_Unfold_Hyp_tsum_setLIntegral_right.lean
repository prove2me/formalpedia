-- Prove2me | Theorems.hex_49.hex_15.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_tsum_setLIntegral_right
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.tsum_setLIntegral_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:42:46.692715+00:00
-- url     : https://prove2.me/theorems/49153a07-1207-4ae2-94cf-978b64000d7d
-- title:
--   Hyp: tsum set LIntegral right
-- statement:
--   The Hyp construction uses the tsum set LIntegral right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L116-L121

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.tsum_setLIntegral_right (h : Hyp ν u L D Λ E S) (q g : G) :
    ∑' ξ : L, ∫⁻ Y in D, E.indicator 1 (q * u ξ * u Y * g) ∂ν =
      ∫⁻ Z, E.indicator 1 (q * u Z * g) ∂ν := by sorry

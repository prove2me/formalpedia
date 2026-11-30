-- Prove2me | Theorems.hex_ce.hex_61.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_tsum_weight
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.tsum_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:51.365314+00:00
-- url     : https://prove2.me/theorems/ce61457a-58dc-4b96-90fd-c79d33ecc757
-- title:
--   Hyp: tsum weight
-- statement:
--   The Hyp construction uses the tsum weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L195-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L195-L198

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
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.tsum_weight (h : Hyp ν u L D Λ E S) (g : G) : ∑' p : Λ, weight ν u D E (p * g) = ν D := by sorry

-- Prove2me | Theorems.hex_ae.hex_23.Thm_GlobalTheory_CompanionTheory_HtKernel_norm_twK_le
-- name    : GlobalTheory.CompanionTheory.HtKernel.norm_twK_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:02.652566+00:00
-- url     : https://prove2.me/theorems/ae23cc0d-e490-5a7a-ae56-835de652a6a9
-- title:
--   Ht Kernel: norm tw K le
-- statement:
--   The Ht Kernel construction uses the norm tw K le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L64-L80

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
variable (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.HtKernel.norm_twK_le (θ : Twist μ) (f : CC K n) (x : G1 K n) :
    ‖twK θ f x‖ ≤ ‖twK θ (normCC f) x‖ := by sorry

-- Prove2me | Theorems.hex_6c.hex_1e.Thm_GlobalTheory_CompanionTheory_HtKernel_twKQ_mk
-- name    : GlobalTheory.CompanionTheory.HtKernel.twKQ_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:02.917488+00:00
-- url     : https://prove2.me/theorems/6c1ebb1c-530c-5d09-91f5-8a6398e85cd1
-- title:
--   Ht Kernel: tw KQ mk
-- statement:
--   The Ht Kernel construction uses the tw KQ mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L315-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L315-L321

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

theorem GlobalTheory.CompanionTheory.HtKernel.twKQ_mk (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure]
    (θ : Twist μ) (f : CC K n) (x : G1 K n) : twKQ θ f (mk (Gam K n) x) = twK θ f x := by sorry

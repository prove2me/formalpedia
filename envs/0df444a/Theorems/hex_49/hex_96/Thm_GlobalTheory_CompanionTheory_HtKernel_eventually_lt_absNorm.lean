-- Prove2me | Theorems.hex_49.hex_96.Thm_GlobalTheory_CompanionTheory_HtKernel_eventually_lt_absNorm
-- name    : GlobalTheory.CompanionTheory.HtKernel.eventually_lt_absNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:10.183619+00:00
-- url     : https://prove2.me/theorems/4996de47-e11b-5a75-a0bc-3cd203560765
-- title:
--   Ht Kernel: eventually lt abs Norm
-- statement:
--   The Ht Kernel construction uses the eventually lt abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L270-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L270-L277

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
open AutomorphicForm
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] properSpace_adic

theorem GlobalTheory.CompanionTheory.HtKernel.eventually_lt_absNorm (Y : ℝ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, Y < Ideal.absNorm v.asIdeal := by sorry

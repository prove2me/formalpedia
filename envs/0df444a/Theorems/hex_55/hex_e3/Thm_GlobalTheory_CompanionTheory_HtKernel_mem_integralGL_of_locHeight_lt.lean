-- Prove2me | Theorems.hex_55.hex_e3.Thm_GlobalTheory_CompanionTheory_HtKernel_mem_integralGL_of_locHeight_lt
-- name    : GlobalTheory.CompanionTheory.HtKernel.mem_integralGL_of_locHeight_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:02.641131+00:00
-- url     : https://prove2.me/theorems/55e3059e-5951-5859-9810-bb3a1c48555c
-- title:
--   Ht Kernel: mem integral GL of loc Height lt
-- statement:
--   The Ht Kernel construction uses the mem integral GL of loc Height lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L208-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L208-L218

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

theorem GlobalTheory.CompanionTheory.HtKernel.mem_integralGL_of_locHeight_lt {v : HeightOneSpectrum (𝓞 K)} {g : GL (Fin n) (v.adicCompletion K)}
    (h : locHeight g < Ideal.absNorm v.asIdeal) : g ∈ GLnLocal.integralGL (v.adicCompletion K) n := by sorry

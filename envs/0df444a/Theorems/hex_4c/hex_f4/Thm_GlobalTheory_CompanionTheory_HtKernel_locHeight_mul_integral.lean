-- Prove2me | Theorems.hex_4c.hex_f4.Thm_GlobalTheory_CompanionTheory_HtKernel_locHeight_mul_integral
-- name    : GlobalTheory.CompanionTheory.HtKernel.locHeight_mul_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:06.851971+00:00
-- url     : https://prove2.me/theorems/4cf41570-41ba-5985-9a67-18c41feb95d9
-- title:
--   Ht Kernel: loc Height mul integral
-- statement:
--   The Ht Kernel construction uses the loc Height mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L151-L157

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

theorem GlobalTheory.CompanionTheory.HtKernel.locHeight_mul_integral {v : HeightOneSpectrum (𝓞 K)} (a u : GL (Fin n) (v.adicCompletion K))
    (hu : u ∈ GLnLocal.integralGL (v.adicCompletion K) n) : locHeight (a * u) = locHeight a := by sorry

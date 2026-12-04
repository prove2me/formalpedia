-- Prove2me | Theorems.hex_bd.hex_28.Thm_GlobalTheory_CompanionTheory_HtKernel_isOpen_integral_everywhere
-- name    : GlobalTheory.CompanionTheory.HtKernel.isOpen_integral_everywhere
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:56:54.626717+00:00
-- url     : https://prove2.me/theorems/bd28cd2f-2128-5bac-81cb-af84f1252ce1
-- title:
--   Ht Kernel: is Open integral everywhere
-- statement:
--   The Ht Kernel construction uses the is Open integral everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L159-L165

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

theorem GlobalTheory.CompanionTheory.HtKernel.isOpen_integral_everywhere :
    IsOpen {u : AdelicGLn.AdelicGL K n | ∀ v : HeightOneSpectrum (𝓞 K), finAt v u ∈ GLnLocal.integralGL (v.adicCompletion K) n} := by sorry

-- Prove2me | Theorems.hex_d9.hex_c4.Thm_GlobalTheory_CompanionTheory_HtKernel_continuous_locHeight
-- name    : GlobalTheory.CompanionTheory.HtKernel.continuous_locHeight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:24:03.866151+00:00
-- url     : https://prove2.me/theorems/d9c41572-867c-5104-8186-a5f167444d24
-- title:
--   Ht Kernel: continuous loc Height
-- statement:
--   The Ht Kernel construction uses the continuous loc Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L92-L102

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
variable {E : Type*} [NormedField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.HtKernel.continuous_locHeight : Continuous (locHeight : GL (Fin n) E → ℝ) := by sorry

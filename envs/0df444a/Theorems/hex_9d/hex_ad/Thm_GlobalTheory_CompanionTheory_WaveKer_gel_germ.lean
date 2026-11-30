-- Prove2me | Theorems.hex_9d.hex_ad.Thm_GlobalTheory_CompanionTheory_WaveKer_gel_germ
-- name    : GlobalTheory.CompanionTheory.WaveKer.gel_germ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:28:15.977299+00:00
-- url     : https://prove2.me/theorems/9dad64e7-b160-5b83-8cda-f05f03a2a428
-- title:
--   Wave Ker: gel germ
-- statement:
--   The Wave Ker construction uses the gel germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelExistence.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelExistence.lean#L49-L54

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveKer
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveKer.gel_germ (s : Bool) (m : ℕ) {f : Mat n → V} {x : Mat n} (h : f =ᶠ[𝓝 x] 0) :
    gel s m f =ᶠ[𝓝 x] 0 := by sorry

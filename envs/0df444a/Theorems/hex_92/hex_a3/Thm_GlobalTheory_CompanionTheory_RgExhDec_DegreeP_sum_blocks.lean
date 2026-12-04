-- Prove2me | Theorems.hex_92.hex_a3.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_sum_blocks
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.sum_blocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:00.536954+00:00
-- url     : https://prove2.me/theorems/92a37741-55cd-5d9e-b183-be910b6309a7
-- title:
--   Degree P: sum blocks
-- statement:
--   The Degree P construction uses the sum blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L541-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L541-L545

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.sum_blocks (B : GradBasis A) {N : Type*} [AddCommMonoid N] (f : Fin n → N) :
    ∑ p, f p = ∑ k : Fin (dims n B.j 0), f (stdBlocks (dims n B.j) B.hj ⟨0, k⟩) +
      (∑ k : Fin (dims n B.j 1), f (stdBlocks (dims n B.j) B.hj ⟨1, k⟩) +
      ∑ k : Fin (dims n B.j 2), f (stdBlocks (dims n B.j) B.hj ⟨2, k⟩)) := by sorry

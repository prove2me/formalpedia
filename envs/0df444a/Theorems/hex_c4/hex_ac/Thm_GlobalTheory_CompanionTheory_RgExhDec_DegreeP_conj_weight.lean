-- Prove2me | Theorems.hex_c4.hex_ac.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_conj_weight
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.conj_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:04:13.73501+00:00
-- url     : https://prove2.me/theorems/c4ac5010-84de-532c-a4dc-0dbd7a6e9294
-- title:
--   Degree P: conj weight
-- statement:
--   The Degree P construction uses the conj weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L280-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L280-L302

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
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.conj_weight {U Ui : Matrix (Fin n) (Fin n) ℂ} (hUi : Ui * U = 1) (d : Fin n → ℂ) (p q : Fin n) :
    (U * Matrix.diagonal d * Ui) * (U * Matrix.single p q 1 * Ui) -
      (U * Matrix.single p q 1 * Ui) * (U * Matrix.diagonal d * Ui) =
      (d p - d q) • (U * Matrix.single p q 1 * Ui) := by sorry

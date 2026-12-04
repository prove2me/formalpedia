-- Prove2me | Theorems.hex_4e.hex_1e.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_W_weight
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.W_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:08:55.85827+00:00
-- url     : https://prove2.me/theorems/4e1eb5ce-24c3-520b-bf04-df09530c54c7
-- title:
--   Degree P: W weight
-- statement:
--   The Degree P construction uses the W weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L208-L214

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

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.W_weight (F : Filt X A) {Y : Matrix (Fin n) (Fin n) ℂ} {k : ℤ} (hw : A * Y - Y * A = (k : ℂ) • Y)
    {ψ : Module.Dual ℂ X.V} (hψ : ψ ∈ W F) : ψ ∘ₗ actM X.E Y ∈ W F := by sorry

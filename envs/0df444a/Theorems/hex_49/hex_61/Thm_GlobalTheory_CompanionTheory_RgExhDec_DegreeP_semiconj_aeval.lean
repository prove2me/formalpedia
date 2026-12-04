-- Prove2me | Theorems.hex_49.hex_61.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_semiconj_aeval
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.semiconj_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:04:14.552791+00:00
-- url     : https://prove2.me/theorems/496121f9-35b4-56af-802c-7a7852441477
-- title:
--   Degree P: semiconj aeval
-- statement:
--   The Degree P construction uses the semiconj aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L143-L150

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
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.semiconj_aeval {a b z : R} (h : a * z = z * b) (p : ℂ[X]) : aeval a p * z = z * aeval b p := by sorry

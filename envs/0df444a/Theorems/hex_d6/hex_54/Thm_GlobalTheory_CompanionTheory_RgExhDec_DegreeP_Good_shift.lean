-- Prove2me | Theorems.hex_d6.hex_54.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_Good_shift
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.Good.shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:20.573202+00:00
-- url     : https://prove2.me/theorems/d654e297-92bb-5015-8d6a-d46668a2c569
-- title:
--   Good: shift
-- statement:
--   The Good construction uses the shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L168-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L168-L176

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.Good.shift {c : ℝ} {p : ℂ[X]} (hp : Good c p) {k : ℝ} (hk : 0 ≤ k) :
    Good c (p.comp (X + C (k : ℂ))) := by sorry

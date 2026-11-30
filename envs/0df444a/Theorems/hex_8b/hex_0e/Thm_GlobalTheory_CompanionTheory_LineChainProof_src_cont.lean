-- Prove2me | Theorems.hex_8b.hex_0e.Thm_GlobalTheory_CompanionTheory_LineChainProof_src_cont
-- name    : GlobalTheory.CompanionTheory.LineChainProof.src_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:21.896285+00:00
-- url     : https://prove2.me/theorems/8b0edbdf-80e1-5a75-8e4f-be383a9d1799
-- title:
--   Line Chain Proof: src cont
-- statement:
--   The Line Chain Proof construction uses the src cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L22-L27

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof

theorem GlobalTheory.CompanionTheory.LineChainProof.src_cont {u g : ℝ → ℂ} (R : ℝ) (hu : Continuous u) (hg : Continuous g) :
    Continuous (src R u g) := by sorry

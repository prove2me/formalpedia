-- Prove2me | Theorems.hex_8a.hex_5a.Thm_GlobalTheory_CompanionTheory_LineChainProof_hasDerivAt_wt
-- name    : GlobalTheory.CompanionTheory.LineChainProof.hasDerivAt_wt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:32.505636+00:00
-- url     : https://prove2.me/theorems/8a5a1971-0a9d-5da5-aa6b-ff5874a922e1
-- title:
--   Line Chain Proof: has Deriv At wt
-- statement:
--   The Line Chain Proof construction uses the has Deriv At wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L29-L48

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

theorem GlobalTheory.CompanionTheory.LineChainProof.hasDerivAt_wt {u g : ℝ → ℂ} {z : ℂ} {t : ℝ} (R : ℝ)
    (h : HasDerivAt u (z * u t + g t) t) :
    HasDerivAt (wt R u) (2 * (z.re + R) * wt R u t + src R u g t) t := by sorry

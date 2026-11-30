-- Prove2me | Theorems.hex_6b.hex_8b.Thm_GlobalTheory_CompanionTheory_PathCoef_sum_mapDomain_mul
-- name    : GlobalTheory.CompanionTheory.PathCoef.sum_mapDomain_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:57:01.290397+00:00
-- url     : https://prove2.me/theorems/6b8b6327-167a-5b03-9821-b445d5f2dea1
-- title:
--   Path Coef: sum map Domain mul
-- statement:
--   The Path Coef construction uses the sum map Domain mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentLeftRule.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentLeftRule.lean#L22-L24

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
import Definitions.hex_41.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathCoef
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PathCoef.sum_mapDomain_mul {ι κ : Type} (f : κ → ι) (l : κ →₀ ℂ) (w : ι → ℂ) :
    ((l.mapDomain f).sum fun i r => r * w i) = l.sum fun q r => r * w (f q) := by sorry

-- Prove2me | Theorems.hex_4f.hex_54.Thm_GlobalTheory_CompanionTheory_PackEmb_step_cont
-- name    : GlobalTheory.CompanionTheory.PackEmb.step_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:55.42402+00:00
-- url     : https://prove2.me/theorems/4f548de4-74aa-507d-a005-586a45e80e93
-- title:
--   Pack Emb: step cont
-- statement:
--   The Pack Emb construction uses the step cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ToL2CongrOnUnitaryBis.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ToL2CongrOnUnitaryBis.lean#L28-L30

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.PackEmb.step_cont {X : GMod n} {c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)} (h : ContOK ε X c) (z : ℂ) (j : Fin n) :
    ContOK ε (step X z) (stepCoef X z c j) := by sorry

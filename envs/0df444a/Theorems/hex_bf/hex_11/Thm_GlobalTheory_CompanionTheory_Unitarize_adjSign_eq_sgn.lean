-- Prove2me | Theorems.hex_bf.hex_11.Thm_GlobalTheory_CompanionTheory_Unitarize_adjSign_eq_sgn
-- name    : GlobalTheory.CompanionTheory.Unitarize.adjSign_eq_sgn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:29:17.598161+00:00
-- url     : https://prove2.me/theorems/bf118c8d-4f08-5444-b64d-8ebb3773fe0c
-- title:
--   Unitarize: adj Sign eq sgn
-- statement:
--   The Unitarize construction uses the adj Sign eq sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUnitaryImage.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUnitaryImage.lean#L28-L31

import Mathlib
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_ab.hex_6e.Def_Formalism_RealPlaceAnalysis_StatementA
import Definitions.hex_52.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsUnitaryImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unitarize
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.CompanionTheory.Unitarize.adjSign_eq_sgn (ε : Fin n → Bool) (a b : Fin n) :
    adjSign ε a b = ((Formalism.REAL.sgn ε a b : ℝ) : ℂ) := by sorry

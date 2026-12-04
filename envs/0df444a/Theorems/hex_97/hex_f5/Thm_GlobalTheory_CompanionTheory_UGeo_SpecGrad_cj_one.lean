-- Prove2me | Theorems.hex_97.hex_f5.Thm_GlobalTheory_CompanionTheory_UGeo_SpecGrad_cj_one
-- name    : GlobalTheory.CompanionTheory.UGeo.SpecGrad.cj_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:46.082776+00:00
-- url     : https://prove2.me/theorems/97f52560-de20-5135-95c5-98a04bf7cc72
-- title:
--   Spec Grad: cj one
-- statement:
--   The Spec Grad construction uses the cj one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L43-L44

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_5f.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo GlobalTheory.CompanionTheory.UGeo.SpecGrad
variable {n : ℕ}
variable {U : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.UGeo.SpecGrad.cj_one (h2 : U * Uᴴ = 1) : cj U (fun _ => 1) = 1 := by sorry

-- Prove2me | Theorems.hex_63.hex_87.Thm_GlobalTheory_CompanionTheory_UGeo_SpecGrad_nsq_cj
-- name    : GlobalTheory.CompanionTheory.UGeo.SpecGrad.nsq_cj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:32:46.76336+00:00
-- url     : https://prove2.me/theorems/638718bd-7ad4-58d9-bedf-d81a0d38cf0a
-- title:
--   Spec Grad: nsq cj
-- statement:
--   The Spec Grad construction uses the nsq cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L102-L110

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

theorem GlobalTheory.CompanionTheory.UGeo.SpecGrad.nsq_cj (h1 : Uᴴ * U = 1) (d : Fin n → ℝ) (y : Fin n → ℂ) :
    nsq (cj U d *ᵥ y) = ∑ i, d i ^ 2 * ‖(Uᴴ *ᵥ y) i‖ ^ 2 := by sorry

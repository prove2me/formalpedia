-- Prove2me | Theorems.hex_ca.hex_46.Thm_GlobalTheory_CompanionTheory_UGeo_Est_nsq_add_le
-- name    : GlobalTheory.CompanionTheory.UGeo.Est.nsq_add_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:48.884477+00:00
-- url     : https://prove2.me/theorems/ca462f7b-a101-537c-9329-26e008383f09
-- title:
--   Est: nsq add le
-- statement:
--   The Est construction uses the nsq add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HilbertSchmidtProjectionBound.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HilbertSchmidtProjectionBound.lean#L15-L20

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_41.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo GlobalTheory.CompanionTheory.UGeo.Est
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UGeo.Est.nsq_add_le (u v : Fin n → ℂ) : nsq (u + v) ≤ 2 * nsq u + 2 * nsq v := by sorry

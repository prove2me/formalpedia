-- Prove2me | Theorems.hex_d8.hex_97.Thm_GlobalTheory_CompanionTheory_UGeo_mem_KG_of_mem_maxK
-- name    : GlobalTheory.CompanionTheory.UGeo.mem_KG_of_mem_maxK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:35.634342+00:00
-- url     : https://prove2.me/theorems/d8976fb1-74f6-5af8-b5c3-f3f553447b72
-- title:
--   UGeo: mem KG of mem max K
-- statement:
--   The UGeo construction uses the mem KG of mem max K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IwasawaParabolicCompactFactorization.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IwasawaParabolicCompactFactorization.lean#L11-L25

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_11.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo

theorem GlobalTheory.CompanionTheory.UGeo.mem_KG_of_mem_maxK {n : ℕ} {ε : Fin n → Bool} {k : S7.UJ ε} (hk : k ∈ GlobalTheory.FlagMeas.maxK ε) :
    k ∈ S7.KG ε := by sorry

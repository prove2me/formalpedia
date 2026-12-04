-- Prove2me | Theorems.hex_94.hex_cd.Thm_GlobalTheory_CompanionTheory_UGeo_isCompact_KG_set
-- name    : GlobalTheory.CompanionTheory.UGeo.isCompact_KG_set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:41.055502+00:00
-- url     : https://prove2.me/theorems/94cd1ebc-502c-5109-9257-a35f9de7d0eb
-- title:
--   UGeo: is Compact KG set
-- statement:
--   The UGeo construction uses the is Compact KG set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/UnitaryMaximalCompactIsCompact.lean#L59-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/UnitaryMaximalCompactIsCompact.lean#L59-L86

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_73.hex_50.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompact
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo

theorem GlobalTheory.CompanionTheory.UGeo.isCompact_KG_set : ∀ (n : ℕ) (ε : Fin n → Bool),
    IsCompact ((S7.KG ε : Subgroup (S7.UJ ε)) : Set (S7.UJ ε)) := by sorry

-- Prove2me | Theorems.hex_74.hex_e3.Thm_GlobalTheory_T_unitary_maximal_compact_is_compact
-- name    : GlobalTheory.T.unitary_maximal_compact_is_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:30:27.710023+00:00
-- url     : https://prove2.me/theorems/74e3c5f9-9093-522a-8c06-9c7f15834c21
-- title:
--   T: unitary maximal compact is compact
-- statement:
--   The T construction uses the unitary maximal compact is compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/UnitaryMaximalCompactIsCompactStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/UnitaryMaximalCompactIsCompactStatement.lean#L7-L8

import Mathlib
import Definitions.hex_73.hex_50.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompact
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_maximal_compact_is_compact : ∀ (n : ℕ) (ε : Fin n → Bool), IsCompact ((S7.KG ε : Subgroup (S7.UJ ε)) : Set (S7.UJ ε)) := by sorry

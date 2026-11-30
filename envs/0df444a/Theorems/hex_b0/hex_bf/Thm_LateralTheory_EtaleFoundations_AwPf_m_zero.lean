-- Prove2me | Theorems.hex_b0.hex_bf.Thm_LateralTheory_EtaleFoundations_AwPf_m_zero
-- name    : LateralTheory.EtaleFoundations.AwPf.m_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:18.720397+00:00
-- url     : https://prove2.me/theorems/b0bff940-1507-5758-b49f-7d0f22dd1a8a
-- title:
--   Aw Pf: m zero
-- statement:
--   The Aw Pf construction uses the m zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAwPf.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAwPf.lean#L22-L29

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_56.hex_f6.Def_Development_EtaleCohomology_TateTwists_LeafAwPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AwPf

theorem LateralTheory.EtaleFoundations.AwPf.m_zero (p r : ℕ) (h1 : p + (r + 1) ≤ p + r + 1) (h2 : (p + 1) + r ≤ p + r + 1) :
    SimplexCategory.δ 0 ≫ sb p (r + 1) h1 = sb (p + 1) r h2 := by sorry

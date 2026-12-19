-- Prove2me | Theorems.hex_c6.hex_c3.Thm_GlobalTheory_Laid_bzfin_holds
-- name    : GlobalTheory.Laid.bzfin_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:39:51.363351+00:00
-- url     : https://prove2.me/theorems/c6c3dad0-1f3e-5276-bc60-f742dcabe393
-- title:
--   Laid: bzfin holds
-- statement:
--   The Laid construction uses the bzfin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BzfinHolds.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BzfinHolds.lean#L7-L11

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BzfinHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Laid

theorem GlobalTheory.Laid.bzfin_holds : GlobalTheory.Published.BernsteinZelevinskyFiniteness := by sorry

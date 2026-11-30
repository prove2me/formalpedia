-- Prove2me | Theorems.hex_71.hex_6d.Thm_DiscreteGroups_sglob_DzLc_monotone_twoBlocks
-- name    : DiscreteGroups.sglob.DzLc.monotone_twoBlocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:03:17.318255+00:00
-- url     : https://prove2.me/theorems/716deb38-cfbf-5b07-b7e9-4ee41c054260
-- title:
--   Dz Lc: monotone two Blocks
-- statement:
--   The Dz Lc construction uses the monotone two Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L41-L45

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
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
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}

theorem DiscreteGroups.sglob.DzLc.monotone_twoBlocks (a : ℕ) : Monotone (GlobalTheory.FiniteGL.twoBlocks N a) := by sorry

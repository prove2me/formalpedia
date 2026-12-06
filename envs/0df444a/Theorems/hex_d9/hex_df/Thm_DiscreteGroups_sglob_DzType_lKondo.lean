-- Prove2me | Theorems.hex_d9.hex_df.Thm_DiscreteGroups_sglob_DzType_lKondo
-- name    : DiscreteGroups.sglob.DzType.lKondo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:10:14.922374+00:00
-- url     : https://prove2.me/theorems/d9df0ce7-7274-5d1e-afb1-1950b780928f
-- title:
--   Dz Type: l Kondo
-- statement:
--   The Dz Type construction uses the l Kondo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKondo.lean#L20-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKondo.lean#L20-L99

import Mathlib
import Definitions.hex_fd.hex_ba.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKLink
import Definitions.hex_79.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKName
import Definitions.hex_50.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
import Definitions.hex_46.hex_ed.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKSchur
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_10.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_GeneralLinearFunctionExtendZeroEndPropertiesStatement
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_8f.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKondo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
open Kon
set_option linter.style.haveILetI false

theorem DiscreteGroups.sglob.DzType.lKondo : LKondo := by sorry

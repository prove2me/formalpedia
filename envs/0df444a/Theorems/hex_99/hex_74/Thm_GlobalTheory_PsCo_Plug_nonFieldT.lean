-- Prove2me | Theorems.hex_99.hex_74.Thm_GlobalTheory_PsCo_Plug_nonFieldT
-- name    : GlobalTheory.PsCo.Plug.nonFieldT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:11:12.494259+00:00
-- url     : https://prove2.me/theorems/9974d00a-4e0a-5ea6-b4b1-83c88efb2154
-- title:
--   Plug: non Field T
-- statement:
--   The Plug construction uses the non Field T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonFieldTypeVanishingX.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonFieldTypeVanishingX.lean#L112-L113

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_72.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTermStatement
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishingStatement
import Definitions.hex_a4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EllipticPartStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.PsCo.Plug.nonFieldT : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.NonFieldTypeVanishingX := by sorry

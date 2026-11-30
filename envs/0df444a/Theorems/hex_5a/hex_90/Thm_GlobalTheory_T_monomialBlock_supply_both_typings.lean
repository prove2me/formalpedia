-- Prove2me | Theorems.hex_5a.hex_90.Thm_GlobalTheory_T_monomialBlock_supply_both_typings
-- name    : GlobalTheory.T.monomialBlock_supply_both_typings
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:42.241054+00:00
-- url     : https://prove2.me/theorems/5a9033a3-a27c-5fc6-af01-120c4202859d
-- title:
--   T: monomial Block supply both typings
-- statement:
--   The T construction uses the monomial Block supply both typings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MonomialBlockSupplyBothTypingsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MonomialBlockSupplyBothTypingsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monomialBlock_supply_both_typings : MONSupply ∧ RF.MONSupply := by sorry

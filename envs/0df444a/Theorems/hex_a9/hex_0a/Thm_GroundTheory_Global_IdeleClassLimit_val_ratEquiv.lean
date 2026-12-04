-- Prove2me | Theorems.hex_a9.hex_0a.Thm_GroundTheory_Global_IdeleClassLimit_val_ratEquiv
-- name    : GroundTheory.Global.IdeleClassLimit.val_ratEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:03:59.777024+00:00
-- url     : https://prove2.me/theorems/a90a0594-dd5e-5ab7-a1dd-acefec4666a6
-- title:
--   Idele Class Limit: val rat Equiv
-- statement:
--   The Idele Class Limit construction uses the val rat Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Theory.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Theory.lean#L76-L80

import Mathlib
import Definitions.hex_bf.hex_e4.Def_GroundTheory_GlobalFields_IdeleClassGroup_NatCardTateOfIsCyclic
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic

theorem GroundTheory.Global.IdeleClassLimit.val_ratEquiv (c : IdeleClassGroup ℚ) :
    val (ratEquiv c) = cycDegree (reciprocityMap c) := by sorry

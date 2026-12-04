-- Prove2me | Theorems.hex_76.hex_e1.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_eq_ideleClassSymbol
-- name    : GroundTheory.Global.IdeleClassLimit.abstractSymbol_eq_ideleClassSymbol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:23:07.017413+00:00
-- url     : https://prove2.me/theorems/76e16c79-220d-58a8-bc7a-522911d6ac0c
-- title:
--   Idele Class Limit: abstract Symbol eq idele Class Symbol
-- statement:
--   The Idele Class Limit construction uses the abstract Symbol eq idele Class Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/Layers.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/Layers.lean#L100-L106

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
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
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.abstractSymbol_eq_ideleClassSymbol [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
    (hL : L.1 ≤ K.1 ⊔ zhatField) :
    abstractSymbol K L = Abelianization.of.comp (ideleClassSymbol L.1
      (range_diagonal_le_ker_ideleSymbol_of_le_sup_zhatField K L hL)) := by sorry

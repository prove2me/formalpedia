-- Prove2me | Theorems.hex_68.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm_eq_one
-- name    : GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:44.424364+00:00
-- url     : https://prove2.me/theorems/68754399-7839-50c6-bfea-4397c6c946d2
-- title:
--   Idele Class Limit: abstract Symbol idele Class Norm eq one
-- statement:
--   The Idele Class Limit construction uses the abstract Symbol idele Class Norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/NormSquare.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/NormSquare.lean#L33-L35

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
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
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm_eq_one (c : IdeleClassGroup L.1) :
    abstractSymbol K L (FiniteSubfield.ideleClassNorm hKL.out c) = 1 := by sorry

-- Prove2me | Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
-- name    : GroundTheory.Global.FiniteSubfield.coe_openSubgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:05:32.274014+00:00
-- url     : https://prove2.me/theorems/62f0ce25-f9ca-5ad1-9ad7-28c9dba59fd9
-- title:
--   Finite Subfield: coe open Subgroup
-- statement:
--   The Finite Subfield construction uses the coe open Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/InfKerDegreeLeOfLeSupZhatField.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/InfKerDegreeLeOfLeSupZhatField.lean#L21-L23

import Mathlib
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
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
open GroundTheory.Global.FiniteSubfield

theorem GroundTheory.Global.FiniteSubfield.coe_openSubgroup (F : FiniteSubfield) :
    (F.openSubgroup : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) = F.1.fixingSubgroup := by sorry

attribute [defeq] GroundTheory.Global.FiniteSubfield.coe_openSubgroup

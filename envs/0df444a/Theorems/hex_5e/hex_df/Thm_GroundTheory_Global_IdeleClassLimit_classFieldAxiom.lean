-- Prove2me | Theorems.hex_5e.hex_df.Thm_GroundTheory_Global_IdeleClassLimit_classFieldAxiom
-- name    : GroundTheory.Global.IdeleClassLimit.classFieldAxiom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:14:38.17815+00:00
-- url     : https://prove2.me/theorems/5edfed8c-24ba-55f6-a6fe-49ccf04607c9
-- title:
--   Idele Class Limit: class Field Axiom
-- statement:
--   The Idele Class Limit construction uses the class Field Axiom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/NatCardTateOfIsCyclic.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/NatCardTateOfIsCyclic.lean#L43-L47

import Mathlib
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_eb.hex_6e.Def_GroundTheory_LocalFields_HerbrandCyclic
import Definitions.hex_bf.hex_e4.Def_GroundTheory_GlobalFields_IdeleClassGroup_NatCardTateOfIsCyclic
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
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield

theorem GroundTheory.Global.IdeleClassLimit.classFieldAxiom : ClassFieldAxiom (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleClassLimit := by sorry

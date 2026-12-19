-- Prove2me | Theorems.hex_a7.hex_dc.Thm_P2M_GlobalTheory_T_transfer_of_rule4__b8c142f0b37b
-- name    : P2M_GlobalTheory_T_transfer_of_rule4__b8c142f0b37b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:19:33.407483+00:00
-- url     : https://prove2.me/theorems/a7dc254b-2aee-5be0-8d93-392a2072f37f
-- title:
--   P2 M Global Theory T transfer of rule4  b8c142f0b37b: P2 M Global Theory T transfer of rule4  b8c142f0b37b
-- statement:
--   The P2 M Global Theory T transfer of rule4  b8c142f0b37b construction uses the P2 M Global Theory T transfer of rule4  b8c142f0b37b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyRuleConstantAlongDeformationOfClausesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyRuleConstantAlongDeformationOfClausesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyRuleConstantAlongDeformationOfClauses
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyRuleConstantAlongDeformationOfClausesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_transfer_of_rule4__b8c142f0b37b : ∀ κ : Rule, Rule4 κ → Transfer κ := by sorry

alias «GlobalTheory».«T».«transfer_of_rule4'» := P2M_GlobalTheory_T_transfer_of_rule4__b8c142f0b37b

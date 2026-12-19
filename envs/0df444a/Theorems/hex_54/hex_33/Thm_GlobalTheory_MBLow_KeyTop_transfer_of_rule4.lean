-- Prove2me | Theorems.hex_54.hex_33.Thm_GlobalTheory_MBLow_KeyTop_transfer_of_rule4
-- name    : GlobalTheory.MBLow.KeyTop.transfer_of_rule4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:37:40.38665+00:00
-- url     : https://prove2.me/theorems/54338a37-f39c-5b0b-a322-d38dc364eca1
-- title:
--   Key Top: transfer of rule4
-- statement:
--   The Key Top construction uses the transfer of rule4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyRuleConstantAlongDeformationOfClauses.lean#L35-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyRuleConstantAlongDeformationOfClauses.lean#L35-L98

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_60.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationBaseRingLocalDomainStatement
import Definitions.hex_40.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFamilyLocalDomainOfTwoFibresStatement
import Definitions.hex_cf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyValueTwoFibresLocalRingStatement
import Definitions.hex_26.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPtOfThetaConstantsAndFirstJetsStatement
import Definitions.hex_1c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyRuleConstantAlongDeformationOfClauses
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
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.KeyTop

theorem GlobalTheory.MBLow.KeyTop.transfer_of_rule4 : ∀ κ : Rule, Rule4 κ → Transfer κ := by sorry

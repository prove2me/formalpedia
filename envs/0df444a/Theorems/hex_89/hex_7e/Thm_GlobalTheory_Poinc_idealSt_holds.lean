-- Prove2me | Theorems.hex_89.hex_7e.Thm_GlobalTheory_Poinc_idealSt_holds
-- name    : GlobalTheory.Poinc.idealSt_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:48:32.218721+00:00
-- url     : https://prove2.me/theorems/897e3e45-9df4-55ce-a167-f5a652a4d88c
-- title:
--   Poinc: ideal St holds
-- statement:
--   The Poinc construction uses the ideal St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFanOrderIdealThetaCompactification.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFanOrderIdealThetaCompactification.lean#L17-L28

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealGluedClopenPiecesStatement
import Definitions.hex_69.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleComponentsClopenPartitionStatement
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupIdealOverClopenComponentStatement
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrdersStatement
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealThetaCompactification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.idealSt_holds : IdealSt := by sorry

-- Prove2me | Theorems.hex_bb.hex_b2.Thm_UpperTheory_V_Z_Sym_Unl_unitFamC
-- name    : UpperTheory.V.Z.Sym.Unl.unitFamC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:22:09.141413+00:00
-- url     : https://prove2.me/theorems/bbb21084-7092-5f60-8653-17c31631063a
-- title:
--   Unl: unit Fam C
-- statement:
--   The Unl construction uses the unit Fam C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/UnlinkedHalfIntegral/UnlinkedHeckeRoots/UnitFamC.lean#L320-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/UnlinkedHalfIntegral/UnlinkedHeckeRoots/UnitFamC.lean#L320-L342

import Definitions.hex_ee.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnitFormC
import Definitions.hex_c7.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UnitFam
import Definitions.hex_cc.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_TsumNormEisensteinTranslate
import Definitions.hex_9e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisSlash
import Definitions.hex_9e.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisVan
import Definitions.hex_ee.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisCoef
import Definitions.hex_70.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EulerianNumeratorThree
import Definitions.hex_ca.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_LevelOne
import Definitions.hex_67.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_MapLk
import Definitions.hex_0c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_UnitFamC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual Polynomial CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af UpperTheory.V.Sd
open scoped MatrixGroups ModularForm
open UpperTheory.V.Sd UpperTheory.V.Z.Sym.Unl

theorem UpperTheory.V.Z.Sym.Unl.unitFamC :
    UpperTheory.V.Z.Sym.Unl.UnitFamC := by sorry

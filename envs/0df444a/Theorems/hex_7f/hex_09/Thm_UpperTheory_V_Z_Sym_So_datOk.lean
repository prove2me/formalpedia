-- Prove2me | Theorems.hex_7f.hex_09.Thm_UpperTheory_V_Z_Sym_So_datOk
-- name    : UpperTheory.V.Z.Sym.So.datOk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:43.141308+00:00
-- url     : https://prove2.me/theorems/7f09e9c0-9de1-57f5-bc6f-79839f9a7077
-- title:
--   So: dat Ok
-- statement:
--   The So construction uses the dat Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/CharacterShapes/FiniteOrbits/LocalLevelOutsideSigma.lean#L132-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/CharacterShapes/FiniteOrbits/LocalLevelOutsideSigma.lean#L132-L176

import Definitions.hex_08.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_UnitaryThreeTestFunctionHeckeRelations
import Definitions.hex_b1.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_SigMain
import Definitions.hex_26.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ResCardAndUniformizer
import Definitions.hex_ab.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_LocalLevelOutsideSigma
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.So.LocalDataValidity

theorem UpperTheory.V.Z.Sym.So.datOk :
    UpperTheory.V.Z.Sym.So.DatOk := by sorry

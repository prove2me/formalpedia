-- Prove2me | Theorems.hex_51.hex_eb.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_charAbs
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.charAbs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:50:50.154713+00:00
-- url     : https://prove2.me/theorems/51ebea9b-edec-5c68-aaf3-7a9057bc97bc
-- title:
--   Imaginary Quadratic Eta Character: char Abs
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the char Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/CharAbs.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/CharAbs.lean#L57-L67

import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_WinUpDown
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterAbsoluteValuePower
import Definitions.hex_da.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitary
import Definitions.hex_dc.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_CharAbs
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.charAbs :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.CharAbs := by sorry

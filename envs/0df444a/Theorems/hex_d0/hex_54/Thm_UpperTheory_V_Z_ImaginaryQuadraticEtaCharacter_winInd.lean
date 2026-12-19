-- Prove2me | Theorems.hex_d0.hex_54.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_winInd
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.winInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T06:19:09.287423+00:00
-- url     : https://prove2.me/theorems/d0546b13-e15f-563f-8221-ac1a89e34bdc
-- title:
--   Imaginary Quadratic Eta Character: win Ind
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the win Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/WinInd.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/WinInd.lean#L18-L33

import Definitions.hex_8b.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_CrossG
import Definitions.hex_e7.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_UnrOne
import Definitions.hex_a4.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NormVal
import Definitions.hex_61.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinInd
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

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.winInd :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.WinInd := by sorry

-- Prove2me | Theorems.hex_74.hex_3c.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_suppSmo
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppSmo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:53:50.043494+00:00
-- url     : https://prove2.me/theorems/743cd3be-607f-500f-bf68-551fb51cfcfe
-- title:
--   Imaginary Quadratic Eta Character: supp Smo
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the supp Smo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/SuppSmo.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/SuppSmo.lean#L6-L12

import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_WinUpDown
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_de.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SuppSmo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppSmo :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.SuppSmo := by sorry

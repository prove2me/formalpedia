-- Prove2me | Theorems.hex_d7.hex_51.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_suppSmo1
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppSmo1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:59:00.412245+00:00
-- url     : https://prove2.me/theorems/d751db3b-6d27-54b5-9756-0b302c555a35
-- title:
--   Imaginary Quadratic Eta Character: supp Smo1
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the supp Smo1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/SuppSmo1.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/SuppSmo1.lean#L6-L10

import Definitions.hex_45.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_Bridge
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_cc.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SuppSmo1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppSmo1 :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.SuppSmo1 := by sorry

-- Prove2me | Theorems.hex_64.hex_39.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_adWit
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adWit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T06:23:16.193347+00:00
-- url     : https://prove2.me/theorems/6439d0fc-bb8c-50eb-b3d5-c6423c72d456
-- title:
--   Imaginary Quadratic Eta Character: ad Wit
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the ad Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/AdWit.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/AdWit.lean#L9-L17

import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta
import Definitions.hex_9f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SumCardLe
import Definitions.hex_e3.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AdSysOf
import Definitions.hex_e1.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AnEx
import Definitions.hex_44.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NotDih
import Definitions.hex_e3.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AdWit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adWit :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.AdWit := by sorry

-- Prove2me | Theorems.hex_6b.hex_f0.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_adSysOf
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adSysOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:05:29.698154+00:00
-- url     : https://prove2.me/theorems/6bf07f6d-134e-5ce3-81a2-cb9fe94415ce
-- title:
--   Imaginary Quadratic Eta Character: ad Sys Of
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the ad Sys Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/AdSysOf.lean#L110-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/AdSysOf.lean#L110-L164

import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta
import Definitions.hex_16.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FrobeniusEigenvaluesTraceZeroAdjoint
import Definitions.hex_a4.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NormVal
import Definitions.hex_40.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PolFacts
import Definitions.hex_90.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusPowerCompatibility
import Definitions.hex_e3.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AdSysOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter GroundTheory.Global.SemiLocal
open Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Base UpperTheory.V.Published UpperTheory.V.Sd
open UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.AdjointSystem

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adSysOf :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.AdSysOf := by sorry

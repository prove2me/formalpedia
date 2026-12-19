-- Prove2me | Theorems.hex_92.hex_60.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_notDih
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.notDih
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:01:00.716469+00:00
-- url     : https://prove2.me/theorems/92604e3c-6ae5-5308-9337-28559500d436
-- title:
--   Imaginary Quadratic Eta Character: not Dih
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the not Dih property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/NotDih.lean#L53-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/NotDih.lean#L53-L106

import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta
import Definitions.hex_6e.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_ToIdeleSq
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_IsClosedSmall
import Definitions.hex_2b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqTopOfIrreducibleOverAlgClosed
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_44.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NotDih
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.EG GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.DirichletHecke
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar)

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.notDih :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.NotDih := by sorry

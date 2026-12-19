-- Prove2me | Theorems.hex_a0.hex_88.Thm_UpperTheory_V_Z_Kato_WeilSphericalRecords_twNew
-- name    : UpperTheory.V.Z.Kato.WeilSphericalRecords.twNew
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T03:03:35.790677+00:00
-- url     : https://prove2.me/theorems/a088f773-4d88-5f9d-805c-2953ba2a1517
-- title:
--   Weil Spherical Records: tw New
-- statement:
--   The Weil Spherical Records construction uses the tw New property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/TorsionFreeOfField.lean#L132-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/TorsionFreeOfField.lean#L132-L148

import Definitions.hex_1d.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWit
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_13.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PRepNew
import Definitions.hex_c0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpoEqZeroOfPow
import Definitions.hex_c6.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_TorsionFreeOfField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp GlobalTheory.HeckeGal
open UpperTheory.V UpperTheory.V.Af
open scoped Matrix
open UpperTheory.V.Z.Kato.WeilSphericalRecords.TwistNewform

theorem UpperTheory.V.Z.Kato.WeilSphericalRecords.twNew :
    Af.HypothesesH → GlobalTheory.Ord2.TwNewQ := by sorry

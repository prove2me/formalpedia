-- Prove2me | Theorems.hex_4b.hex_c3.Thm_UpperTheory_V_Z_Kato_WeilSphericalRecords_recSph
-- name    : UpperTheory.V.Z.Kato.WeilSphericalRecords.recSph
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T09:56:37.441877+00:00
-- url     : https://prove2.me/theorems/4bc34848-bce0-5381-9281-2950d95b964f
-- title:
--   Weil Spherical Records: rec Sph
-- statement:
--   The Weil Spherical Records construction uses the rec Sph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/RecSph.lean#L76-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/RecSph.lean#L76-L113

import Definitions.hex_1d.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWit
import Definitions.hex_6c.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_OfSupportHolds
import Definitions.hex_37.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_UnlSph
import Definitions.hex_41.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_QuadraticCharpolySplitting_RcChars
import Definitions.hex_e1.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InertiaFixesRootsOfUnityPrimeToResidueChar
import Definitions.hex_51.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlainTorExistsChars
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfUnr
import Definitions.hex_9a.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_RecSph
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GalOfCusp UpperTheory.Zero.LLC UpperTheory.V.Af
open UpperTheory.V UpperTheory.V.Z.Win UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.WeilSphericalRecords
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Kato.WeilSphericalRecords.SphericalReciprocity

theorem UpperTheory.V.Z.Kato.WeilSphericalRecords.recSph :
    Af.Hypotheses₂ → RecSph := by sorry

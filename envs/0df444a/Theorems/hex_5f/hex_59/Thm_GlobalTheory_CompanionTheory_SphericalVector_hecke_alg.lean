-- Prove2me | Theorems.hex_5f.hex_59.Thm_GlobalTheory_CompanionTheory_SphericalVector_hecke_alg
-- name    : GlobalTheory.CompanionTheory.SphericalVector.hecke_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:24.232846+00:00
-- url     : https://prove2.me/theorems/5f59913a-af66-5465-9bf0-474a7c4f4752
-- title:
--   Spherical Vector: hecke alg
-- statement:
--   The Spherical Vector construction uses the hecke alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L318-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L318-L328

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_2a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SphericalVector.hecke_alg {s w D a b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0)
    (hD : a * b * w = b * b * (s⁻¹ * s⁻¹) * D) :
    b * s⁻¹ * (s * s * w + D) = s * (a + b) * w := by sorry

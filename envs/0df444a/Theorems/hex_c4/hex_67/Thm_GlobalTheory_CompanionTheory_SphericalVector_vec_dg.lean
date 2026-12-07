-- Prove2me | Theorems.hex_c4.hex_67.Thm_GlobalTheory_CompanionTheory_SphericalVector_vec_dg
-- name    : GlobalTheory.CompanionTheory.SphericalVector.vec_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:10.440611+00:00
-- url     : https://prove2.me/theorems/c467816a-7b3f-5cfd-8ee6-b9f35b8c8d33
-- title:
--   Spherical Vector: vec dg
-- statement:
--   The Spherical Vector construction uses the vec dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L34-L37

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

theorem GlobalTheory.CompanionTheory.SphericalVector.vec_dg (a d : Fˣ) (r : Fin 2 → F) :
    r ᵥ* ((dg2 a d : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = ![r 0 * a, r 1 * d] := by sorry

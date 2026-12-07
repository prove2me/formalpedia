-- Prove2me | Theorems.hex_b3.hex_f0.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_det_scalar_diagonal_mul
-- name    : GlobalTheory.CompanionTheory.WhittakerCentral.det_scalar_diagonal_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:37.688526+00:00
-- url     : https://prove2.me/theorems/b3f02b8f-71ac-5c96-820a-d4aaff8173ad
-- title:
--   Whittaker Central: det scalar diagonal mul
-- statement:
--   The Whittaker Central construction uses the det scalar diagonal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L31-L36

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerCentral
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerCentral.det_scalar_diagonal_mul (a : Fˣ) (g : GL (Fin 2) F) :
    GeneralLinearGroup.det (dg2 a a * g) = a * a * GeneralLinearGroup.det g := by sorry

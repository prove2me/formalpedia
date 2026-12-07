-- Prove2me | Theorems.hex_4e.hex_ac.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_row_vector_scalar_diagonal_mul
-- name    : GlobalTheory.CompanionTheory.WhittakerCentral.row_vector_scalar_diagonal_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:25.711807+00:00
-- url     : https://prove2.me/theorems/4eaca26a-64bf-53c5-8004-410892ce3ab8
-- title:
--   Whittaker Central: row vector scalar diagonal mul
-- statement:
--   The Whittaker Central construction uses the row vector scalar diagonal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L38-L44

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

theorem GlobalTheory.CompanionTheory.WhittakerCentral.row_vector_scalar_diagonal_mul (a h : Fˣ) (x : F) (g : GL (Fin 2) F) :
    ![(h : F), h * x] ᵥ* ((dg2 a a * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      ![((a * h : Fˣ) : F), ((a * h : Fˣ) : F) * x] ᵥ* (g : Matrix (Fin 2) (Fin 2) F) := by sorry

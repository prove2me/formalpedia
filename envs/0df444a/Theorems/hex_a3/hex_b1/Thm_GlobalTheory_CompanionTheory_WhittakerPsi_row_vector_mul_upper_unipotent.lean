-- Prove2me | Theorems.hex_a3.hex_b1.Thm_GlobalTheory_CompanionTheory_WhittakerPsi_row_vector_mul_upper_unipotent
-- name    : GlobalTheory.CompanionTheory.WhittakerPsi.row_vector_mul_upper_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:29.829489+00:00
-- url     : https://prove2.me/theorems/a3b1fa42-9051-56e1-95c4-789a2eadbfa2
-- title:
--   Whittaker Psi: row vector mul upper unipotent
-- statement:
--   The Whittaker Psi construction uses the row vector mul upper unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerAdditiveCharacterEquivariance.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerAdditiveCharacterEquivariance.lean#L23-L28

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerPsi.row_vector_mul_upper_unipotent (h y x : F) (g : GL (Fin 2) F) :
    ![h, h * y] ᵥ* ((uni2 x * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      ![h, h * (y + x)] ᵥ* (g : Matrix (Fin 2) (Fin 2) F) := by sorry

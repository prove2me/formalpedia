-- Prove2me | Theorems.hex_59.hex_84.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_row_vector_scalar_diagonal_mul
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.row_vector_scalar_diagonal_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:33.70058+00:00
-- url     : https://prove2.me/theorems/5984bc07-c2dc-58d6-bfc4-516487146f54
-- title:
--   Damped Whittaker Gauge: row vector scalar diagonal mul
-- statement:
--   The Damped Whittaker Gauge construction uses the row vector scalar diagonal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L164-L170

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.row_vector_scalar_diagonal_mul (a : Fˣ) (k : GL (Fin 2) F) (u v : F) :
    ![u, v] ᵥ* ((dg2 a 1 * k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      ![u * a, v] ᵥ* (k : Matrix (Fin 2) (Fin 2) F) := by sorry

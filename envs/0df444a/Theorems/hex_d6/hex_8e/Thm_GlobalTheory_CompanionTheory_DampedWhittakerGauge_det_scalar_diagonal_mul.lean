-- Prove2me | Theorems.hex_d6.hex_8e.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_det_scalar_diagonal_mul
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.det_scalar_diagonal_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:57.788656+00:00
-- url     : https://prove2.me/theorems/d68edaba-ac42-5252-b88e-af0165590a9d
-- title:
--   Damped Whittaker Gauge: det scalar diagonal mul
-- statement:
--   The Damped Whittaker Gauge construction uses the det scalar diagonal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L157-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L157-L162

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

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.det_scalar_diagonal_mul (a : Fˣ) (k : GL (Fin 2) F) :
    GeneralLinearGroup.det (dg2 a 1 * k) = a * GeneralLinearGroup.det k := by sorry

-- Prove2me | Theorems.hex_75.hex_a4.Thm_CompanionTheory_WaveGrid_Coef_global_regularity_jacobi
-- name    : CompanionTheory.WaveGrid.Coef.global_regularity_jacobi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:45:52.337746+00:00
-- url     : https://prove2.me/theorems/75a45292-898d-571b-bb14-db33d4310473
-- title:
--   Coef: global regularity jacobi
-- statement:
--   The Coef construction uses the global regularity jacobi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SmoothCoefficientBessel.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SmoothCoefficientBessel.lean#L8-L10

import Definitions.hex_c9.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothAtBuiltPlace
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Definitions.hex_50.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SmoothCoefficientBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.QuantumDeterminants MeasureTheory

theorem CompanionTheory.WaveGrid.Coef.global_regularity_jacobi : GRegJ := by sorry

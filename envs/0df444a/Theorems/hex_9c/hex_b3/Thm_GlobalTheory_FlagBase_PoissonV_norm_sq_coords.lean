-- Prove2me | Theorems.hex_9c.hex_b3.Thm_GlobalTheory_FlagBase_PoissonV_norm_sq_coords
-- name    : GlobalTheory.FlagBase.PoissonV.norm_sq_coords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:36:04.82906+00:00
-- url     : https://prove2.me/theorems/9cb3ad21-566a-5e38-bffb-531a068de6e1
-- title:
--   Poisson V: norm sq coords
-- statement:
--   The Poisson V construction uses the norm sq coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PoissonSummationInfinitePlaceGaussianLattice.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PoissonSummationInfinitePlaceGaussianLattice.lean#L53-L56

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SummableLatticeExpNegPiMulNormSqDiv
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.PoissonV
variable (ι κ : Type) [Fintype ι] [Fintype κ]
open MeasureTheory NumberField Matrix Finset
variable (ι κ : Type) [Fintype ι] [Fintype κ]

theorem GlobalTheory.FlagBase.PoissonV.norm_sq_coords (x : EuclideanSpace ℂ (ι × κ)) :
    ∑ w, ∑ a, ‖_root_.GlobalTheory.FlagBase.PoissonV.coords ι κ x w a‖ ^ 2 = ‖x‖ ^ 2 := by sorry

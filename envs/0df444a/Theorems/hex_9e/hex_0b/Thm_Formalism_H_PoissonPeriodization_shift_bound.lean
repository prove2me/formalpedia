-- Prove2me | Theorems.hex_9e.hex_0b.Thm_Formalism_H_PoissonPeriodization_shift_bound
-- name    : Formalism.H.PoissonPeriodization.shift_bound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:27:11.279403+00:00
-- url     : https://prove2.me/theorems/9e0b9b65-2951-470b-bb85-30e41d8dff13
-- title:
--   Poisson Periodization: shift bound
-- statement:
--   The Poisson Periodization construction uses the shift bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/Periodization.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/Periodization.lean#L62-L77

import Definitions.hex_7a.hex_5c.Def_Formalism_LatticeTheta_LatticeSummableDecay
import Definitions.hex_2e.hex_bb.Def_Formalism_LatticeTheta_LatticeThetaProofs_Periodization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Asymptotics Complex Metric
open scoped RealInnerProductSpace
noncomputable section
open Formalism Formalism.H
open Formalism.H.PoissonPeriodization
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem Formalism.H.PoissonPeriodization.shift_bound {b : ℝ} (hb : 0 ≤ b) {R : ℝ} (hR : 0 ≤ R) (y x : V) (hx : ‖x‖ ≤ R) :
    (1 + ‖y + x‖) ^ (-b) ≤ (1 + R) ^ b * (1 + ‖y‖) ^ (-b) := by sorry

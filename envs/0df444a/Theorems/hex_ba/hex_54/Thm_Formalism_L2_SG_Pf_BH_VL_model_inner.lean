-- Prove2me | Theorems.hex_ba.hex_54.Thm_Formalism_L2_SG_Pf_BH_VL_model_inner
-- name    : Formalism.L2.SG.Pf.BH.VL.model_inner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:24.387957+00:00
-- url     : https://prove2.me/theorems/ba54ca72-a96c-5d5f-b867-c8c4d5afd261
-- title:
--   VL: model inner
-- statement:
--   The VL construction uses the model inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L239-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L239-L261

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.BH.VL.model_inner (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
    [MeasurableSpace E1] [BorelSpace E1] [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
    [MeasurableSpace E2] [BorelSpace E2] (B : ℝ) (hB : 0 ≤ B) {s : ℝ} (hs : 0 < s) :
    ∫⁻ y1 : E1, ∫⁻ y2 : E2, ∫⁻ y3 : E1,
      (if (‖y1‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal B + (‖y2‖₊ : ℝ≥0∞) ^ 2 + (‖y3‖₊ : ℝ≥0∞) ^ 2 <
          ENNReal.ofReal (s ^ 2) then (1 : ℝ≥0∞) else 0) =
      ∫⁻ y1 : E1, ∫⁻ y3 : E1, volume (Metric.ball (0 : E2) (Real.sqrt (s ^ 2 - (‖y1‖ ^ 2 + B) - ‖y3‖ ^ 2))) := by sorry

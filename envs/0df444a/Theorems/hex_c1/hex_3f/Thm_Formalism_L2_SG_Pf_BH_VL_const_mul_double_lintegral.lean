-- Prove2me | Theorems.hex_c1.hex_3f.Thm_Formalism_L2_SG_Pf_BH_VL_const_mul_double_lintegral
-- name    : Formalism.L2.SG.Pf.BH.VL.const_mul_double_lintegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:23.162562+00:00
-- url     : https://prove2.me/theorems/c13f0247-a8a1-5679-8e34-ab6c56225152
-- title:
--   VL: const mul double lintegral
-- statement:
--   The VL construction uses the const mul double lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L336-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L336-L340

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

theorem Formalism.L2.SG.Pf.BH.VL.const_mul_double_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : ℝ≥0∞) (ha : a ≠ ⊤) (f : X → X → ℝ≥0∞) :
    a * ∫⁻ Y, ∫⁻ Y', f Y Y' ∂μ ∂μ = ∫⁻ Y, ∫⁻ Y', a * f Y Y' ∂μ ∂μ := by sorry

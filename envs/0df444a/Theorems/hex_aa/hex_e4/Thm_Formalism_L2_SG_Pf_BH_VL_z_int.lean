-- Prove2me | Theorems.hex_aa.hex_e4.Thm_Formalism_L2_SG_Pf_BH_VL_z_int
-- name    : Formalism.L2.SG.Pf.BH.VL.z_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:33:52.314017+00:00
-- url     : https://prove2.me/theorems/aae4a467-4c23-5d29-a140-fc2a3692fb94
-- title:
--   VL: z int
-- statement:
--   The VL construction uses the z int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L72-L78

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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

theorem Formalism.L2.SG.Pf.BH.VL.z_int {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    {R1 R2 s : ℝ} (hs : 0 < s) (h1 : 0 ≤ R1) (h2 : 0 ≤ R2) :
    ∫⁻ Z, (if ENNReal.ofReal R1 + (‖Z‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal R2 < ENNReal.ofReal (s ^ 2)
      then (1 : ℝ≥0∞) else 0) ∂ν = ν (Metric.ball 0 (Real.sqrt (s ^ 2 - R1 - R2))) := by sorry

-- Prove2me | Theorems.hex_bb.hex_71.Thm_Formalism_L2_SG_Pf_BH_VL_meas_ind
-- name    : Formalism.L2.SG.Pf.BH.VL.meas_ind
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:20.320492+00:00
-- url     : https://prove2.me/theorems/bb717f5c-2f66-585a-99b1-5b50940c885d
-- title:
--   VL: meas ind
-- statement:
--   The VL construction uses the meas ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L168-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L168-L176

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_ee.hex_ab.Thm_Formalism_FourierDecayAlt_P_B7_meas_ind
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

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

theorem Formalism.L2.SG.Pf.BH.VL.meas_ind (c : Fin r → ℂ) (s : ℝ) :
    Measurable fun p : Mt k r × Mt k r × Mt k r => ind (k := k) (r := r) c s p.1 p.2.1 p.2.2 := by sorry

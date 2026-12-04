-- Prove2me | Theorems.hex_5c.hex_13.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_mem_range_Tm
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.mem_range_Tm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:19:18.120492+00:00
-- url     : https://prove2.me/theorems/5c131f21-5767-500a-b106-f257d6877a63
-- title:
--   Energy Conv J: mem range Tm
-- statement:
--   The Energy Conv J construction uses the mem range Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MeasurableSetNotUH.lean#L232-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MeasurableSetNotUH.lean#L232-L233

import Mathlib
import Definitions.hex_78.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasMulF
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.mem_range_Tm (C : Choice X θ) (τ : D.what₂.Tau) {m : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS}
    (hm : Matrix.of m ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)) : m ∈ Set.range (Tm C τ) := by sorry

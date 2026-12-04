-- Prove2me | Theorems.hex_c6.hex_c4.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sum_low
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.sum_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:46.349816+00:00
-- url     : https://prove2.me/theorems/c6c47d62-c9e5-51b6-93a3-f1c7efa99feb
-- title:
--   Energy Conv J: sum low
-- statement:
--   The Energy Conv J construction uses the sum low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L105-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L105-L135

import Mathlib
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_0c.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SsetOfSloc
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
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {k r : ℕ}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.sum_low {n : ℕ} (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ) (a : ℕ) (ha : a ≤ r)
    (w : Fin (2 * r + k + 1) → ℂ) (hw : ∀ i : Fin (2 * r + k + 1), a ≤ i.val → w i = 0) :
    Q *ᵥ w = ∑ b : Fin r, (if b.val < a then w (eI k r b) else 0) • (Q *ᵥ bvec (eI k r b)) := by sorry

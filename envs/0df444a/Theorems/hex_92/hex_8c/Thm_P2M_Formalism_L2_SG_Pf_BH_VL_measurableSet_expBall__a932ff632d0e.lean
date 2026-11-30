-- Prove2me | Theorems.hex_92.hex_8c.Thm_P2M_Formalism_L2_SG_Pf_BH_VL_measurableSet_expBall__a932ff632d0e
-- name    : P2M_Formalism_L2_SG_Pf_BH_VL_measurableSet_expBall__a932ff632d0e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:33:54.474107+00:00
-- url     : https://prove2.me/theorems/928ccb86-1238-5a9c-a5cd-8cc3c9802127
-- title:
--   P2 M Formalism L2 SG Pf BH VL measurable Set exp Ball  a932ff632d0e: P2 M Formalism L2 SG Pf BH VL measurable Set exp Ball  a932ff632d0e
-- statement:
--   The P2 M Formalism L2 SG Pf BH VL measurable Set exp Ball  a932ff632d0e construction uses the P2 M Formalism L2 SG Pf BH VL measurable Set exp Ball  a932ff632d0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L57-L62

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

theorem P2M_Formalism_L2_SG_Pf_BH_VL_measurableSet_expBall__a932ff632d0e (S : Set (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)) (t : ℝ) :
    MeasurableSet (expBall (k := k) (r := r) S t) := by sorry

alias «Formalism».«L2».«SG».«Pf».«BH».«VL».«measurableSet_expBall'» := P2M_Formalism_L2_SG_Pf_BH_VL_measurableSet_expBall__a932ff632d0e

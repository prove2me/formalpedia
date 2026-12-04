-- Prove2me | Theorems.hex_8a.hex_4f.Thm_Formalism_L2_SG_Pf_OBT_orbInt_zero
-- name    : Formalism.L2.SG.Pf.OBT.orbInt_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:31.355488+00:00
-- url     : https://prove2.me/theorems/8a4f7c5e-0ed1-5ac1-b5a5-bbad8fbef7d7
-- title:
--   OBT: orb Int zero
-- statement:
--   The OBT construction uses the orb Int zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/OneBesselTor.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/OneBesselTor.lean#L61-L63

import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_bb.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OneBesselTor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OBT
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.OBT.orbInt_zero (L : LocBessel k r) (g : Mx k r) (ν : Measure (PairSp k r)) :
    OrbInt L (fun _ => 0) g ν = 0 := by sorry

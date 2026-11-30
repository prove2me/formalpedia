-- Prove2me | Theorems.hex_b0.hex_af.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_left
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hJ_sub_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:16:59.417267+00:00
-- url     : https://prove2.me/theorems/b0af76fa-ddc9-4c31-bf06-a4fa8a54864d
-- title:
--   Unitary Isometries: h J sub left
-- statement:
--   The Unitary Isometries construction uses the h J sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L53-L54

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hJ_sub_left (x x' y : Fin n → ℂ) : hJ ε (x - x') y = hJ ε x y - hJ ε x' y := by sorry

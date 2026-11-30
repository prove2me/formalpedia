-- Prove2me | Theorems.hex_62.hex_52.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_one
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.isIsom_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:27.289056+00:00
-- url     : https://prove2.me/theorems/625257df-cea3-5dc3-b494-1a2facd3cf83
-- title:
--   Unitary Isometries: is Isom one
-- statement:
--   The Unitary Isometries construction uses the is Isom one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L79-L79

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

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.isIsom_one : IsIsom ε 1 := by sorry

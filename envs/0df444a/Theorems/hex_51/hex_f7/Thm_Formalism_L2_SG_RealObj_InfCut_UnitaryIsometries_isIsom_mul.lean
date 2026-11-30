-- Prove2me | Theorems.hex_51.hex_f7.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_mul
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.isIsom_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:29.183089+00:00
-- url     : https://prove2.me/theorems/51f712cd-2a2b-51ea-9496-b0404bf5cef9
-- title:
--   Unitary Isometries: is Isom mul
-- statement:
--   The Unitary Isometries construction uses the is Isom mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L81-L81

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

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.isIsom_mul {A B : Matrix (Fin n) (Fin n) ℂ} (hA : IsIsom ε A) (hB : IsIsom ε B) : IsIsom ε (A * B) := by sorry

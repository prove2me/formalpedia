-- Prove2me | Theorems.hex_9b.hex_f6.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_smul
-- name    : Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:01:59.720103+00:00
-- url     : https://prove2.me/theorems/9bf6f67b-2a8d-5de7-a38f-a95648c7a0b4
-- title:
--   Inf Cut: hilbert schmidt smul
-- statement:
--   The Inf Cut construction uses the hilbert schmidt smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L121-L123

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']

theorem Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_smul [FiniteDimensional ℂ V'] (c : ℂ) (A : V' →L[ℂ] V) : hs2 (c • A) = ‖c‖ ^ 2 * hs2 A := by sorry

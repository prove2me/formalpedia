-- Prove2me | Theorems.hex_b0.hex_93.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_comp_left
-- name    : Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_comp_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:10.359412+00:00
-- url     : https://prove2.me/theorems/b0931113-6a42-53b1-92ed-b78bc66c26e0
-- title:
--   Inf Cut: hilbert schmidt comp left
-- statement:
--   The Inf Cut construction uses the hilbert schmidt comp left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L108-L111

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

theorem Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_comp_left [FiniteDimensional ℂ V'] (A : V' →L[ℂ] V) (T : V →L[ℂ] V) (hT : ∀ x, ‖T x‖ = ‖x‖) :
    hs2 (T.comp A) = hs2 A := by sorry

-- Prove2me | Theorems.hex_5a.hex_6e.Thm_Formalism_L2_SG_RealObj_InfCut_hsb_eq_adj
-- name    : Formalism.L2.SG.RealObj.InfCut.hsb_eq_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:16:01.689405+00:00
-- url     : https://prove2.me/theorems/5a6ead9c-b272-5f80-8b3c-1341902aebec
-- title:
--   Inf Cut: hsb eq adj
-- statement:
--   The Inf Cut construction uses the hsb eq adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L87-L98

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

theorem Formalism.L2.SG.RealObj.InfCut.hsb_eq_adj [FiniteDimensional ℂ V] [CompleteSpace V] [CompleteSpace V'] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ V') (A : V' →L[ℂ] V) :
    ∑ i, ‖A (b i)‖ ^ 2 = ∑ k, ‖(ContinuousLinearMap.adjoint A) (stdOrthonormalBasis ℂ V k)‖ ^ 2 := by sorry

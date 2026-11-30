-- Prove2me | Theorems.hex_9c.hex_5f.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_inv
-- name    : Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:16:45.136372+00:00
-- url     : https://prove2.me/theorems/9c5ff509-85f3-5fce-b026-a319be118b2d
-- title:
--   Sim: inv
-- statement:
--   The Sim construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L39-L41

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
variable {Kc : Type} [Field Kc] (Oc : Subring Kc) (π : Kc)
variable {Oc π}

theorem Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.inv {x : Kc} {n : ℤ} (hx : Sim Oc π x n) : Sim Oc π x⁻¹ (-n) := by sorry

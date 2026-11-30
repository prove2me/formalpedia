-- Prove2me | Theorems.hex_7a.hex_dc.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_mem
-- name    : Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:50.10896+00:00
-- url     : https://prove2.me/theorems/7adcabd8-221f-5cc1-aafc-da63ad0fa59c
-- title:
--   Sim: mem
-- statement:
--   The Sim construction uses the mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L25-L27

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.mem {x : Kc} (h : Sim Oc π x 0) : x ∈ Oc := by sorry

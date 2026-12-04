-- Prove2me | Theorems.hex_6c.hex_5b.Thm_Formalism_L2_SG_Pf_CarrierBase_transportMatrix_unitary_form
-- name    : Formalism.L2.SG.Pf.CarrierBase.transportMatrix_unitary_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:49.282887+00:00
-- url     : https://prove2.me/theorems/6c5b89a4-8a81-577b-bea4-a43c70d82cfe
-- title:
--   Carrier Base: transport Matrix unitary form
-- statement:
--   The Carrier Base construction uses the transport Matrix unitary form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L234-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L234-L249

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F)
  {g : ℝ} {k r : ℕ} {Qm : Matrix (Fin X.B.I.n) (Fin (2 * r + k + 1)) ℂ}
  {Qim : Matrix (Fin (2 * r + k + 1)) (Fin X.B.I.n) ℂ}

theorem Formalism.L2.SG.Pf.CarrierBase.transportMatrix_unitary_form (hQ : IsTransp X v g k r Qm Qim) :
    (m0Of X u u' v Qm Qim)ᴴ * Formalism.QuantumDeterminants.Hpk k r * m0Of X u u' v Qm Qim = Formalism.QuantumDeterminants.Hpk k r := by sorry

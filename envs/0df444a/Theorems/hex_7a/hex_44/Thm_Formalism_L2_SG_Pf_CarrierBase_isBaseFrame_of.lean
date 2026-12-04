-- Prove2me | Theorems.hex_7a.hex_44.Thm_Formalism_L2_SG_Pf_CarrierBase_isBaseFrame_of
-- name    : Formalism.L2.SG.Pf.CarrierBase.isBaseFrame_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:27:50.76248+00:00
-- url     : https://prove2.me/theorems/7a446071-010e-567d-89be-9ea8bed37525
-- title:
--   Carrier Base: is Base Frame of
-- statement:
--   The Carrier Base construction uses the is Base Frame of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L271-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L271-L288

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

theorem Formalism.L2.SG.Pf.CarrierBase.isBaseFrame_of (hr : r = D.R.rS) (hQ : IsTransp X v g k r Qm Qim) {Wp Wq : Type}
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    (Bs : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (hz : Bs.z = Qim *ᵥ rv X.B.I v (X.zR u))
    (hz' : Bs.z' = Qim *ᵥ rv X.B.I v (X.zR u')) (i : Fin D.R.k) :
    Formalism.FourierDecayAlt.D.IsBaseFrame Bs (Qim *ᵥ X.wfr u' v i) (m0Of X u u' v Qm Qim) := by sorry

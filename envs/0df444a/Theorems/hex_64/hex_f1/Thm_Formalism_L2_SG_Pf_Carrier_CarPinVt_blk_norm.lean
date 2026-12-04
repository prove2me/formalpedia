-- Prove2me | Theorems.hex_64.hex_f1.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_blk_norm
-- name    : Formalism.L2.SG.Pf.Carrier.CarPinVt.blk_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:30.648489+00:00
-- url     : https://prove2.me/theorems/64f1b265-6701-5863-b06f-09b9210ac156
-- title:
--   Car Pin Vt: blk norm
-- statement:
--   The Car Pin Vt construction uses the blk norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WeightDeterminantBlockEq.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WeightDeterminantBlockEq.lean#L23-L32

import Mathlib
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
import Definitions.hex_05.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTIn
import Definitions.hex_08.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HsNormSqEqHilbertSchmidtSq
import Definitions.hex_ea.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WeightDeterminantBlockEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.Carrier.CarPinVt.blk_norm (τ : D.what₂.Tau) (σ : D.host.E →+* ℂ) (hσ : ∀ t, σ t = Formalism.MainNotions.S.plEmb D τ t) (b s m : ℕ)
    (t : D.host.E) :
    ‖((Formalism.MainNotions.S.rhoReal D b s : ℝ) : ℂ) * Formalism.MainNotions.S.plEmb D τ ((-1) ^ m * t)‖ =
      Formalism.FourierDecayAlt.S6.rd D.host.E ^ (-(Formalism.FourierDecayAlt.S6.nuBlock (D.R.rS : ℤ) (b : ℤ) (s : ℤ) : ℝ)) * ‖σ t‖ := by sorry

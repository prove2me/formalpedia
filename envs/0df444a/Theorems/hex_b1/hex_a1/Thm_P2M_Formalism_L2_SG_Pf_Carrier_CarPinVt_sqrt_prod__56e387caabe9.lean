-- Prove2me | Theorems.hex_b1.hex_a1.Thm_P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_sqrt_prod__56e387caabe9
-- name    : P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_sqrt_prod__56e387caabe9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:30:14.520565+00:00
-- url     : https://prove2.me/theorems/b1a11ac8-47d2-5874-8846-c2f53eae30d6
-- title:
--   P2 M Formalism L2 SG Pf Carrier Car Pin Vt sqrt prod  56e387caabe9: P2 M Formalism L2 SG Pf Carrier Car Pin Vt sqrt prod  56e387caabe9
-- statement:
--   The P2 M Formalism L2 SG Pf Carrier Car Pin Vt sqrt prod  56e387caabe9 construction uses the P2 M Formalism L2 SG Pf Carrier Car Pin Vt sqrt prod  56e387caabe9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WeightDeterminantBlockEq.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WeightDeterminantBlockEq.lean#L102-L106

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

theorem P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_sqrt_prod__56e387caabe9 {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Real.sqrt (∏ i, x i) = ∏ i, Real.sqrt (x i) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«CarPinVt».«sqrt_prod'» := P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_sqrt_prod__56e387caabe9

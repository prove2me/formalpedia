-- Prove2me | Theorems.hex_52.hex_85.Thm_P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sum_l__0a3787b350bb
-- name    : P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sum_l__0a3787b350bb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:51.158482+00:00
-- url     : https://prove2.me/theorems/52856295-b16b-5ac2-91c5-647c860533ad
-- title:
--   P2 M Formalism L2 SG Pf Carrier Joint Quot h J sum l  0a3787b350bb: P2 M Formalism L2 SG Pf Carrier Joint Quot h J sum l  0a3787b350bb
-- statement:
--   The P2 M Formalism L2 SG Pf Carrier Joint Quot h J sum l  0a3787b350bb construction uses the P2 M Formalism L2 SG Pf Carrier Joint Quot h J sum l  0a3787b350bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L270-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L270-L275

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sum_l__0a3787b350bb {ι : Type*} [Fintype ι] (x : Fin n → ℂ) (a : ι → ℂ) (y : ι → Fin n → ℂ) (w : Fin n → ℂ) :
    hJ ε (x + ∑ c, a c • y c) w = hJ ε x w + ∑ c, conj (a c) * hJ ε (y c) w := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«JointQuot».«hJ_sum_l'» := P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sum_l__0a3787b350bb

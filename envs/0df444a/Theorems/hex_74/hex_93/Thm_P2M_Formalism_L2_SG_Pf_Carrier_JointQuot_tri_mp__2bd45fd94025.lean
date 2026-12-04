-- Prove2me | Theorems.hex_74.hex_93.Thm_P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_tri_mp__2bd45fd94025
-- name    : P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_tri_mp__2bd45fd94025
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:29:56.892404+00:00
-- url     : https://prove2.me/theorems/7493cdb8-6402-5f6a-a82e-d4b9ca869423
-- title:
--   P2 M Formalism L2 SG Pf Carrier Joint Quot tri mp  2bd45fd94025: P2 M Formalism L2 SG Pf Carrier Joint Quot tri mp  2bd45fd94025
-- statement:
--   The P2 M Formalism L2 SG Pf Carrier Joint Quot tri mp  2bd45fd94025 construction uses the P2 M Formalism L2 SG Pf Carrier Joint Quot tri mp  2bd45fd94025 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L96-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L96-L118

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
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
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_tri_mp__2bd45fd94025 (ρ : ι → ℕ) (ε : ι → ℂ) (hε : ∀ p, MeasurePreserving (fun x : ℂ => ε p * x) volume volume)
    (f : (ι → ℂ) → (ι → ℂ)) (hfm : Measurable f) (G : ι → (ι → ℂ) → (ι → ℂ) → ℂ)
    (hf : ∀ c p, f c p = ε p * c p + G p c (f c))
    (hG : ∀ p c d c' d', (∀ q, ρ q < ρ p → c q = c' q ∧ d q = d' q) → G p c d = G p c' d') :
    MeasurePreserving f volume volume := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«JointQuot».«tri_mp'» := P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_tri_mp__2bd45fd94025

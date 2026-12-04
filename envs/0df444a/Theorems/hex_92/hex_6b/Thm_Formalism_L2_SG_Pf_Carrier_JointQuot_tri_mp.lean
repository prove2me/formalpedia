-- Prove2me | Theorems.hex_92.hex_6b.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_tri_mp
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.tri_mp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:28:47.40645+00:00
-- url     : https://prove2.me/theorems/926be93c-034d-5657-9505-b0eca4403184
-- title:
--   Joint Quot: tri mp
-- statement:
--   The Joint Quot construction uses the tri mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L65-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L65-L94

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

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.tri_mp (ρ : ι → ℕ) (ε : ι → ℂ) (hε : ∀ p, MeasurePreserving (fun x : ℂ => ε p * x) volume volume)
    (g : ι → (ι → ℂ) → ℂ) (hgm : ∀ p, Measurable (g p))
    (hg : ∀ p c c', (∀ q, ρ q < ρ p → c q = c' q) → g p c = g p c') :
    MeasurePreserving (fun c p => ε p * c p + g p c) volume volume := by sorry

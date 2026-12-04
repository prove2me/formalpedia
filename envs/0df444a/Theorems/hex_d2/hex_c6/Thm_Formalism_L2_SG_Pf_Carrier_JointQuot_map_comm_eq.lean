-- Prove2me | Theorems.hex_d2.hex_c6.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_map_comm_eq
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.map_comm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:32.69649+00:00
-- url     : https://prove2.me/theorems/d2c63cd5-3419-52ca-ad68-4d9d8b3ae8c9
-- title:
--   Joint Quot: map comm eq
-- statement:
--   The Joint Quot construction uses the map comm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean#L35-L40

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_04.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_QuotIndepPf
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.map_comm_eq {C' H' : Type*} [MeasurableSpace C'] [MeasurableSpace H'] (μC : Measure C') (φ : C' → H')
    (hφm : Measurable φ) (T : C' → C') (hT : MeasurePreserving T μC μC) (F : H' → H') (hFm : Measurable F)
    (hcomm : ∀ c, F (φ c) = φ (T c)) : (μC.map φ).map F = μC.map φ := by sorry

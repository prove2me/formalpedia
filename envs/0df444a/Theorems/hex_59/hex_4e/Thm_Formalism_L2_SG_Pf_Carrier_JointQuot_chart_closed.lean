-- Prove2me | Theorems.hex_59.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_chart_closed
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.chart_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:40.452522+00:00
-- url     : https://prove2.me/theorems/594e9d43-d274-534d-ab17-b47b4b940c8b
-- title:
--   Joint Quot: chart closed
-- statement:
--   The Joint Quot construction uses the chart closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean#L23-L33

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

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.chart_closed (S : Set H) (κ : H → C) (φ : C → H) (hκ : Continuous κ) (hφ : Continuous φ)
    (hφS : ∀ c, φ c ∈ S) (hφκ : ∀ y ∈ S, φ (κ y) = y) : IsClosed S := by sorry

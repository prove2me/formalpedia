-- Prove2me | Theorems.hex_d4.hex_8b.Thm_MassDataMassesW_kset_inv
-- name    : MassDataMassesW.kset_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:55:14.920954+00:00
-- url     : https://prove2.me/theorems/d48bed45-ebfb-5fcf-bfe8-808e2ec31d74
-- title:
--   Mass Data Masses W: kset inv
-- statement:
--   The Mass Data Masses W construction uses the kset inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FundamentalDomainOfCompactOpen.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FundamentalDomainOfCompactOpen.lean#L20-L21

import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_b2.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NRatBridgeHolds
import Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW
variable {D : D7} (X : HidaSetting D)

theorem MassDataMassesW.kset_inv {x : X.B.I.Gf} (hx : x ∈ X.B.I.Kset) : x⁻¹ ∈ X.B.I.Kset := by sorry

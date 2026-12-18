-- Prove2me | Theorems.hex_c6.hex_9c.Thm_UpperTheory_TNZ_Grp_P_TzE_iota_mk
-- name    : UpperTheory.TNZ.Grp.P_TzE.iota_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:34:03.700374+00:00
-- url     : https://prove2.me/theorems/c69c7fa8-9980-5285-9d70-3285b5c87f73
-- title:
--   P Tz E: iota mk
-- statement:
--   The P Tz E construction uses the iota mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L348-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L348-L349

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_4f.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_IsClosedUnipRad
import Theorems.hex_34.hex_d1.Thm_Formalism_IndefR_Lift_iota_mk
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_TzE
variable {n : ℕ} (G : Grp k n)
variable {G}

theorem UpperTheory.TNZ.Grp.P_TzE.iota_mk (H : Hyp G) (ϖ : kˣ) (m : ℕ) (u : ↥G.NO) :
    iota H ϖ m (QuotientGroup.mk u) = QuotientGroup.mk (Subgroup.inclusion (NO_le H) u) := by sorry

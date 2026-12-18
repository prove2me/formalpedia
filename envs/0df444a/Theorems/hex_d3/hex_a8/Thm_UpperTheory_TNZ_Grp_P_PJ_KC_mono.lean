-- Prove2me | Theorems.hex_d3.hex_a8.Thm_UpperTheory_TNZ_Grp_P_PJ_KC_mono
-- name    : UpperTheory.TNZ.Grp.P_PJ.KC_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:41:05.608545+00:00
-- url     : https://prove2.me/theorems/d3a8cdf9-4c8d-5099-bec3-ae7a30694adf
-- title:
--   P PJ: KC mono
-- statement:
--   The P PJ construction uses the KC mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPowMono.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPowMono.lean#L22-L23

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_5d.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_InPowMono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open UpperTheory.TNZ.Grp.P_PJ
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.P_PJ.KC_mono {a b : ℕ} (hab : a ≤ b) : KC k n b ⊆ KC k n a := by sorry

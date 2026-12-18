-- Prove2me | Theorems.hex_4c.hex_6d.Thm_UpperTheory_TNZ_Grp_P_exGrp_Lv_mono
-- name    : UpperTheory.TNZ.Grp.P_exGrp.Lv_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:10:04.320269+00:00
-- url     : https://prove2.me/theorems/4c6d7182-3d82-5b7c-8b27-9e18c9daa812
-- title:
--   P ex Grp: Lv mono
-- statement:
--   The P ex Grp construction uses the Lv mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L162-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L162-L163

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_71.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PExGrp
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
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_exGrp

theorem UpperTheory.TNZ.Grp.P_exGrp.Lv_mono (ψ : 𝒪[k]ˣ →* ℂˣ) {c c' : ℕ} (h : c ≤ c') (hc : c ∈ Lv ψ) : c' ∈ Lv ψ := by sorry

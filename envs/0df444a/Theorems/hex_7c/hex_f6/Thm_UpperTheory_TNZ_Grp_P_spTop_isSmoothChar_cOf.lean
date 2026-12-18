-- Prove2me | Theorems.hex_7c.hex_f6.Thm_UpperTheory_TNZ_Grp_P_spTop_isSmoothChar_cOf
-- name    : UpperTheory.TNZ.Grp.P_spTop.isSmoothChar_cOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:18:34.541145+00:00
-- url     : https://prove2.me/theorems/7cf6835e-2155-5d3f-9fa7-96bdec6f8d34
-- title:
--   P sp Top: is Smooth Char c Of
-- statement:
--   The P sp Top construction uses the is Smooth Char c Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTop.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTop.lean#L28-L30

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_spTop.isSmoothChar_cOf {n : ℕ} (G : Grp k n) (ν : ∀ a, Fin (G.d a) → kˣ →* ℂˣ) (hν : ∀ a j, IsSmoothChar (ν a j))
    (i : Fin n) : IsSmoothChar (G.cOf ν i) := by sorry

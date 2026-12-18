-- Prove2me | Theorems.hex_7f.hex_9e.Thm_UpperTheory_TNZ_Grp_P_spUniq_eta_mul
-- name    : UpperTheory.TNZ.Grp.P_spUniq.eta_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:08:37.994544+00:00
-- url     : https://prove2.me/theorems/7f9ee48d-506a-58c6-af77-f8c553ed30c0
-- title:
--   P sp Uniq: eta mul
-- statement:
--   The P sp Uniq construction uses the eta mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L22-L23

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_c9.hex_58.Thm_GlobalTheory_QuadSymbol_NormIndex_eta_mul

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
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.P_spUniq.eta_mul (x y : LG G) : G.eta (x * y) = G.eta x * G.eta y := by sorry

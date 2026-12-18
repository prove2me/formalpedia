-- Prove2me | Theorems.hex_d0.hex_f0.Thm_UpperTheory_TNZ_Grp_P_spUniq_mem_etaSp
-- name    : UpperTheory.TNZ.Grp.P_spUniq.mem_etaSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:00:55.274486+00:00
-- url     : https://prove2.me/theorems/d0f03a9a-921d-557f-b1a9-b2db6f2d45dd
-- title:
--   P sp Uniq: mem eta Sp
-- statement:
--   The P sp Uniq construction uses the mem eta Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L49-L52

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta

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
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.TNZ.Grp.P_spUniq.mem_etaSp (ρ : Representation ℂ (LG G) W) (w : W) :
    w ∈ G.etaSp ρ ↔ ∀ m ∈ KG G, ρ m w = G.eta m • w := by sorry

-- Prove2me | Theorems.hex_4a.hex_c6.Thm_UpperTheory_TNZ_Grp_P_spUniq_jm_injective
-- name    : UpperTheory.TNZ.Grp.P_spUniq.jm_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:03:33.674314+00:00
-- url     : https://prove2.me/theorems/4ac63e75-5377-574d-bf4a-77bf011fb0ef
-- title:
--   P sp Uniq: jm injective
-- statement:
--   The P sp Uniq construction uses the jm injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L182-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L182-L185

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {V : Type} [AddCommGroup V] [Module ℂ V] (I : Representation ℂ (GL (Fin n) k) V)

theorem UpperTheory.TNZ.Grp.P_spUniq.jm_injective {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {π : Representation ℂ (GL (Fin n) k) W} {τ : Representation ℂ (GL (Fin n) k) W'} (hτ : IsSmooth τ)
    (f : π.IntertwiningMap τ) (hf : Function.Injective f) : Function.Injective (jm G f) := by sorry

-- Prove2me | Theorems.hex_ae.hex_80.Thm_UpperTheory_TNZ_Grp_P_spUniq_sup_inf_etaSp
-- name    : UpperTheory.TNZ.Grp.P_spUniq.sup_inf_etaSp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:01:34.600662+00:00
-- url     : https://prove2.me/theorems/ae80edd8-a9ab-577b-9b92-8ea1c50eff6e
-- title:
--   P sp Uniq: sup inf eta Sp
-- statement:
--   The P sp Uniq construction uses the sup inf eta Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L145-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L145-L162

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem UpperTheory.TNZ.Grp.P_spUniq.sup_inf_etaSp {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (LG G) W) (hρ : IsSmooth ρ)
    (A B : Submodule ℂ W) (hA : ∀ m : LG G, ∀ w ∈ A, ρ m w ∈ A) (hB : ∀ m : LG G, ∀ w ∈ B, ρ m w ∈ B) :
    (A ⊔ B) ⊓ G.etaSp ρ = A ⊓ G.etaSp ρ ⊔ B ⊓ G.etaSp ρ := by sorry

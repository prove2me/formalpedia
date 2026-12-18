-- Prove2me | Theorems.hex_ca.hex_4a.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__iwahori_of_364c34f4dfe2
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__iwahori_of_364c34f4dfe2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:34:29.284482+00:00
-- url     : https://prove2.me/theorems/ca4a3ead-da53-5157-8b91-1dcca8e19aa2
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  iwahori of 364c34f4dfe2: P2 M Upper Theory TNZ Grp Iwahori  iwahori of 364c34f4dfe2
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  iwahori of 364c34f4dfe2 construction uses the P2 M Upper Theory TNZ Grp Iwahori  iwahori of 364c34f4dfe2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L161-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L161-L216

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.Iwahori₂
variable {G}
variable (G)

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__iwahori_of_364c34f4dfe2 (hΔ : ∀ g ∈ G.JSet, ∀ a, ∃ u : 𝒪[k]ˣ, G.Δ a g = algebraMap 𝒪[k] k u) :
    ∀ g ∈ G.JSet, ∃ v ∈ G.Nbar, v ∈ G.JSet ∧
      ∃ m : Levi k (fun a : Fin G.s => Fin (G.d a)), m ∈ leviK k (m := fun a : Fin G.s => Fin (G.d a)) ∧
        ∃ u ∈ G.NO, g = v * leviEmb k G.e m * u := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«iwahori_of» := P2M_UpperTheory_TNZ_Grp_Iwahori__iwahori_of_364c34f4dfe2

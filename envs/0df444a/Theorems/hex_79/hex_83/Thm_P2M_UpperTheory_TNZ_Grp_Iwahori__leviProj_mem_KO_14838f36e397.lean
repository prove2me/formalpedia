-- Prove2me | Theorems.hex_79.hex_83.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__leviProj_mem_KO_14838f36e397
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__leviProj_mem_KO_14838f36e397
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:58:55.147883+00:00
-- url     : https://prove2.me/theorems/79830860-15d0-52e6-9c7b-7c00e6645a7b
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  levi Proj mem KO 14838f36e397: P2 M Upper Theory TNZ Grp Iwahori  levi Proj mem KO 14838f36e397
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  levi Proj mem KO 14838f36e397 construction uses the P2 M Upper Theory TNZ Grp Iwahori  levi Proj mem KO 14838f36e397 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L147-L157

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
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

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__leviProj_mem_KO_14838f36e397 {s : ℕ} (d : Fin s → ℕ) (hd : ∑ a, d a = n) (p : parab k (stdBlocks d hd))
    (hp : (p : GL (Fin n) k) ∈ KO k (Fin n)) (a : Fin s) :
    leviProj k (stdBlocks d hd) p a ∈ KO k (Fin (d a)) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«leviProj_mem_KO» := P2M_UpperTheory_TNZ_Grp_Iwahori__leviProj_mem_KO_14838f36e397

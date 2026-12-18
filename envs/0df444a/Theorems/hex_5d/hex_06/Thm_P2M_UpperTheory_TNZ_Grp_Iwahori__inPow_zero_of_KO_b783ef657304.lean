-- Prove2me | Theorems.hex_5d.hex_06.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_of_KO_b783ef657304
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_of_KO_b783ef657304
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:09:00.736565+00:00
-- url     : https://prove2.me/theorems/5d06201c-c385-5041-ba74-efe0de241b9d
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  in Pow zero of KO b783ef657304: P2 M Upper Theory TNZ Grp Iwahori  in Pow zero of KO b783ef657304
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  in Pow zero of KO b783ef657304 construction uses the P2 M Upper Theory TNZ Grp Iwahori  in Pow zero of KO b783ef657304 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L41-L44

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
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

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_of_KO_b783ef657304 {g : GL (Fin n) k} (hg : g ∈ KO k (Fin n)) (i j : Fin n) :
    InPow 0 ((g : Matrix (Fin n) (Fin n) k) i j) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«inPow_zero_of_KO» := P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_of_KO_b783ef657304

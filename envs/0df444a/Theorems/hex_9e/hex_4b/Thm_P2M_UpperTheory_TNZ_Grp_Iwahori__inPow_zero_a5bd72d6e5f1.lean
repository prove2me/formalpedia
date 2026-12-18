-- Prove2me | Theorems.hex_9e.hex_4b.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_a5bd72d6e5f1
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_a5bd72d6e5f1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:21:10.859117+00:00
-- url     : https://prove2.me/theorems/9e4b2c4d-569f-5e4d-a1bc-3e030dea2edc
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  in Pow zero a5bd72d6e5f1: P2 M Upper Theory TNZ Grp Iwahori  in Pow zero a5bd72d6e5f1
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  in Pow zero a5bd72d6e5f1 construction uses the P2 M Upper Theory TNZ Grp Iwahori  in Pow zero a5bd72d6e5f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L31-L31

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

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_a5bd72d6e5f1 (a : ℕ) : InPow a (0 : k) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«inPow_zero» := P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_zero_a5bd72d6e5f1
